"""
Data loading utilities for TFP datasets.

Supports:
- Penn World Tables 10.0 (183 countries, 1950-2019)
- Bergeaud-Cette-Lecat (23 countries, 1890-2019)
- Maddison Project Database (historical GDP/capita)
- FRED/BLS Multifactor Productivity
"""

import logging
import pandas as pd
import numpy as np
from pathlib import Path
from typing import Optional, Dict, List
import requests
import os

logger = logging.getLogger(__name__)


DATA_DIR = Path(__file__).parent.parent / "data"


def download_file(url: str, filename: str, force: bool = False) -> Path:
    """Download a file if it doesn't exist."""
    filepath = DATA_DIR / filename
    if filepath.exists() and not force:
        logger.debug("File already exists: %s", filepath)
        return filepath

    logger.info("Downloading %s...", url)
    response = requests.get(url, timeout=60)
    response.raise_for_status()

    filepath.parent.mkdir(parents=True, exist_ok=True)
    filepath.write_bytes(response.content)
    logger.info("Saved to %s", filepath)
    return filepath


def load_penn_world_tables(
    filepath: Optional[Path] = None,
    countries: Optional[List[str]] = None,
) -> pd.DataFrame:
    """
    Load Penn World Tables 10.0 data.

    Returns DataFrame with columns:
    - country: ISO 3-letter code
    - year: Year
    - tfp: TFP at constant 2017 national prices (rtfpna) - USE THIS FOR TIME SERIES
    - tfp_cross: TFP at current PPPs (ctfp) - for cross-country comparison at a point in time
    - output_cross, capital_cross, employment, human_capital: conditioning variables

    Note: ctfp is normalized so USA=1 in each year (useless for time series).
          rtfpna shows actual TFP variation over time and is the correct variable
          for Philippon-style analysis.
    """
    if filepath is None:
        filepath = DATA_DIR / "pwt100.xlsx"

    if not filepath.exists():
        download_file(
            "https://www.rug.nl/ggdc/docs/pwt100.xlsx",
            "pwt100.xlsx"
        )

    # Read the Data sheet
    df = pd.read_excel(filepath, sheet_name="Data")

    # Select relevant columns
    # IMPORTANT: Use rtfpna (constant prices) for time series analysis
    # ctfp is normalized so USA=1 each year - not useful for growth analysis
    cols = {
        "countrycode": "country",
        "year": "year",
        "rtfpna": "tfp",  # TFP at constant 2017 national prices (USE THIS)
        "ctfp": "tfp_cross",  # TFP at current PPPs (for cross-country only)
        "rwtfpna": "tfp_welfare",  # welfare-relevant TFP time series
        "cwtfp": "tfp_welfare_cross",  # welfare-relevant cross-country level
        "cgdpo": "output_cross",  # output-side real GDP at current PPPs
        "cn": "capital_cross",  # capital stock at current PPPs
        "emp": "employment",  # persons engaged (millions)
        "hc": "human_capital",  # human-capital index
    }

    df = df[list(cols.keys())].rename(columns=cols)

    # Filter countries if specified
    if countries:
        df = df[df["country"].isin(countries)]

    # Drop missing values
    df = df.dropna(subset=["tfp"])

    return df.sort_values(["country", "year"]).reset_index(drop=True)


def load_bcl_data(filepath: Optional[Path] = None) -> pd.DataFrame:
    """
    Load Bergeaud-Cette-Lecat long-term productivity database.

    This is the dataset used by Philippon (2023).
    23 countries, 1890-2022.

    Returns DataFrame with columns:
    - country: Country code (ISO 3-letter)
    - year: Year
    - tfp: Total Factor Productivity index
    """
    if filepath is None:
        filepath = DATA_DIR / "bcl_database.xlsx"

    if not filepath.exists():
        # Try to download
        try:
            download_file(
                "https://www.longtermproductivity.com/download/BCLDatabase_online_v2.6.xlsx",
                "bcl_database.xlsx"
            )
        except Exception as e:
            logger.error("BCL data download failed: %s", e)
            logger.info("Please download manually from: http://www.longtermproductivity.com/")
            return pd.DataFrame()

    # Read TFP sheet from Excel
    tfp_wide = pd.read_excel(filepath, sheet_name="TFP")

    # BCL releases have used both an unnamed index column and an explicit
    # ``Year`` header.  Normalize either layout before reshaping.
    if "year" not in tfp_wide.columns:
        if "Year" in tfp_wide.columns:
            tfp_wide = tfp_wide.rename(columns={"Year": "year"})
        elif "Unnamed: 0" in tfp_wide.columns:
            tfp_wide = tfp_wide.rename(columns={"Unnamed: 0": "year"})
        else:
            raise ValueError("Could not identify the year column in the BCL TFP sheet")

    # Drop any unnamed columns
    tfp_wide = tfp_wide[[c for c in tfp_wide.columns if not c.startswith("Unnamed")]]

    # Melt to long format
    country_cols = [c for c in tfp_wide.columns if c != "year" and c != "Euro Area"]
    df = tfp_wide.melt(
        id_vars=["year"],
        value_vars=country_cols,
        var_name="country",
        value_name="tfp"
    )

    # Drop missing values
    df = df.dropna(subset=["tfp"])

    return df.sort_values(["country", "year"]).reset_index(drop=True)


def load_maddison_data(filepath: Optional[Path] = None) -> pd.DataFrame:
    """
    Load Maddison Project Database for historical GDP per capita.

    Useful for very long-run analysis (back to year 1 for some countries).
    Note: This is GDP/capita, not TFP directly.

    Returns DataFrame with columns:
    - country: Country name
    - year: Year
    - gdp_pc: GDP per capita (2011 international dollars)
    """
    if filepath is None:
        filepath = DATA_DIR / "maddison.xlsx"

    if not filepath.exists():
        # Maddison data URL
        download_file(
            "https://www.rug.nl/ggdc/historicaldevelopment/maddison/data/mpd2020.xlsx",
            "maddison.xlsx"
        )

    # Read the Full data sheet
    df = pd.read_excel(filepath, sheet_name="Full data")

    # Rename columns
    cols = {
        "countrycode": "country",
        "year": "year",
        "gdppc": "gdp_pc",
    }

    df = df[list(cols.keys())].rename(columns=cols)
    df = df.dropna(subset=["gdp_pc"])

    return df.sort_values(["country", "year"]).reset_index(drop=True)


def load_bls_tfp(api_key: Optional[str] = None) -> pd.DataFrame:
    """
    Load BLS Multifactor Productivity data via FRED API.

    Requires a FRED API key (free from https://fred.stlouisfed.org/docs/api/api_key.html)

    Returns DataFrame with columns:
    - year: Year
    - tfp: Multifactor Productivity Index (2017=100)
    """
    if api_key is None:
        api_key = os.environ.get("FRED_API_KEY")

    if api_key is None:
        logger.warning("FRED API key not found. Set FRED_API_KEY environment variable "
                       "or pass api_key parameter. Get free key from: "
                       "https://fred.stlouisfed.org/docs/api/api_key.html")
        return pd.DataFrame()

    try:
        from fredapi import Fred
        fred = Fred(api_key=api_key)

        # MFPBS: Multifactor Productivity for Private Business Sector
        series = fred.get_series("MFPBS")

        df = pd.DataFrame({
            "year": series.index.year,
            "tfp": series.values
        })

        # Aggregate to annual (take end of year value)
        df = df.groupby("year").last().reset_index()

        return df

    except ImportError:
        logger.warning("fredapi not installed. Run: pip install fredapi")
        return pd.DataFrame()


def get_country_tfp_series(
    df: pd.DataFrame,
    country: str,
    tfp_col: str = "tfp"
) -> pd.Series:
    """
    Extract TFP time series for a single country.

    Args:
        df: DataFrame with country, year, tfp columns
        country: Country code/name to filter
        tfp_col: Name of TFP column

    Returns:
        Series indexed by year with TFP values
    """
    country_df = df[df["country"] == country].copy()
    country_df = country_df.sort_values("year")
    return pd.Series(
        country_df[tfp_col].values,
        index=country_df["year"].values,
        name=f"{country}_tfp"
    )


def create_country_panel(
    df: pd.DataFrame,
    countries: Optional[List[str]] = None,
    min_years: int = 30,
    tfp_col: str = "tfp"
) -> Dict[str, pd.Series]:
    """
    Create dictionary of TFP series for multiple countries.

    Args:
        df: DataFrame with country, year, tfp columns
        countries: List of countries to include (None = all)
        min_years: Minimum years of data required
        tfp_col: Name of TFP column

    Returns:
        Dictionary mapping country codes to TFP Series
    """
    if countries is None:
        countries = df["country"].unique()

    panel = {}
    for country in countries:
        series = get_country_tfp_series(df, country, tfp_col)
        if len(series) >= min_years:
            panel[country] = series

    return panel


# ---------------------------------------------------------------------------
# Fernald quarterly utilization-adjusted TFP (San Francisco Fed)
# ---------------------------------------------------------------------------

FERNALD_TFP_URL = "https://www.frbsf.org/wp-content/uploads/quarterly_tfp.xlsx"

# Columns we extract from the Fernald sheets (all = 400 * change in natural log,
# i.e. percent change at an annual rate, for the quarterly sheet)
FERNALD_COLUMNS = [
    "dtfp", "dutil", "dtfp_util",
    "dtfp_I", "dtfp_C", "dtfp_I_util", "dtfp_C_util",
]


def _parse_fernald_quarterly(raw: pd.DataFrame) -> pd.DataFrame:
    """
    Parse the raw 'quarterly' sheet of the Fernald xlsx (read with header=1).

    Filters to rows whose date matches 'YYYY:QQ' (the sheet has period-mean
    summary rows in the footer), converts dates to decimal years
    (1995:Q4 -> 1995.75), and coerces the TFP columns to float.

    Separated from load_fernald_tfp so tests can run offline on a
    synthetic frame.
    """
    missing = [c for c in FERNALD_COLUMNS if c not in raw.columns]
    if missing:
        raise ValueError(
            f"Fernald sheet is missing expected columns {missing}. "
            f"Vintage format may have changed. Found: {list(raw.columns)}"
        )

    date_str = raw["date"].astype(str)
    mask = date_str.str.match(r"^\d{4}:Q[1-4]$")
    df = raw.loc[mask, ["date"] + FERNALD_COLUMNS].copy()

    year = date_str[mask].str[:4].astype(int)
    quarter = date_str[mask].str[-1].astype(int)
    df.insert(0, "year_q", year + (quarter - 1) / 4.0)

    df[FERNALD_COLUMNS] = df[FERNALD_COLUMNS].astype(float)
    return df.reset_index(drop=True)


def load_fernald_tfp(filepath: Optional[Path] = None, force: bool = False) -> pd.DataFrame:
    """
    Load Fernald's quarterly utilization-adjusted TFP series for the US
    business sector (FRBSF Working Paper 2012-19, updated).

    Returns DataFrame with columns:
    - year_q: decimal year (1995.75 = 1995:Q4)
    - date: original 'YYYY:QQ' string
    - dtfp: business-sector TFP growth
    - dutil: utilization growth
    - dtfp_util: utilization-adjusted TFP growth (primary series)
    - dtfp_I / dtfp_C: investment- / consumption-sector TFP growth
    - dtfp_I_util / dtfp_C_util: utilization-adjusted sectoral TFP growth

    All growth rates are percent change at an annual rate (400 * dlog).
    The first quarter (1947:Q1) is NaN.
    """
    if filepath is None:
        filepath = download_file(
            FERNALD_TFP_URL, "productivity/fernald_quarterly_tfp.xlsx", force=force
        )

    raw = pd.read_excel(filepath, sheet_name="quarterly", header=1)
    return _parse_fernald_quarterly(raw)


def load_fernald_annual(filepath: Optional[Path] = None) -> pd.DataFrame:
    """
    Load the publisher's own 'annual' sheet from the Fernald xlsx.

    Fernald's annualization: quarterly growth rates are cumulated to a
    quarterly index, averaged for the calendar year, then log-differenced
    (NOT a Q4/Q4 average). Growth rates are annual percent change (100 * dlog).

    Returns DataFrame with columns: year (int) + FERNALD_COLUMNS.
    """
    if filepath is None:
        filepath = download_file(
            FERNALD_TFP_URL, "productivity/fernald_quarterly_tfp.xlsx"
        )

    raw = pd.read_excel(filepath, sheet_name="annual", header=0)
    missing = [c for c in FERNALD_COLUMNS if c not in raw.columns]
    if missing:
        raise ValueError(f"Fernald annual sheet missing columns {missing}")

    year = pd.to_numeric(raw["date"], errors="coerce")
    df = raw.loc[year.notna(), ["date"] + FERNALD_COLUMNS].copy()
    df["date"] = year[year.notna()].astype(int)
    df = df.rename(columns={"date": "year"})
    df[FERNALD_COLUMNS] = df[FERNALD_COLUMNS].astype(float)
    return df.reset_index(drop=True)


def fernald_to_annual(df: pd.DataFrame, col: str = "dtfp_util",
                      method: str = "level_avg") -> pd.Series:
    """
    Aggregate a quarterly Fernald growth-rate column to annual growth.

    method='level_avg' replicates Fernald's official annualization: cumulate
    quarterly dlog (col/400) to a log index, average the log level within
    each calendar year, then difference (x100 -> annual percent change).
    method='mean' is the naive average of quarterly annualized rates.

    Returns Series of annual growth (percent) indexed by int year; the first
    year is dropped (no prior-year level to difference against).
    """
    data = df.dropna(subset=[col])
    years = data["year_q"].astype(int)

    if method == "level_avg":
        log_level = (data[col] / 400.0).cumsum()
        annual_log = log_level.groupby(years.values).mean()
        result = annual_log.diff().dropna() * 100.0
    elif method == "mean":
        result = data[col].groupby(years.values).mean().iloc[1:]
    else:
        raise ValueError(f"Unknown method: {method}")

    result.index.name = "year"
    return result


def load_real_gdp_quarterly(force: bool = False) -> pd.Series:
    """
    Load US real GDP (FRED GDPC1, chained 2017$, SA annual rate) as
    annualized quarterly log growth (400 * dlog).

    Uses FRED's no-key CSV endpoint and caches to data/macro/gdpc1.csv.

    Returns Series indexed by decimal year (1995.75 = Q4).
    """
    filepath = download_file(
        "https://fred.stlouisfed.org/graph/fredgraph.csv?id=GDPC1",
        "macro/gdpc1.csv", force=force,
    )

    df = pd.read_csv(filepath)
    date_col = "observation_date" if "observation_date" in df.columns else "DATE"
    dates = pd.to_datetime(df[date_col])
    year_q = dates.dt.year + (dates.dt.quarter - 1) / 4.0

    growth = 400.0 * np.log(df["GDPC1"].astype(float)).diff()
    series = pd.Series(growth.values, index=year_q.values, name="gdp_growth")
    return series.dropna()


# Philippon's 23 BCL countries
BCL_COUNTRIES = [
    "AUS", "AUT", "BEL", "CAN", "CHE", "DEU", "DNK", "ESP", "FIN", "FRA",
    "GBR", "GRC", "IRL", "ITA", "JPN", "KOR", "NLD", "NOR", "NZL", "PRT",
    "SWE", "TWN", "USA"
]


if __name__ == "__main__":
    # Test data loading
    print("Testing data loaders...")

    # Penn World Tables
    pwt = load_penn_world_tables()
    print(f"PWT: {len(pwt)} rows, {pwt['country'].nunique()} countries")
    print(f"Years: {pwt['year'].min()} - {pwt['year'].max()}")

    # Maddison
    maddison = load_maddison_data()
    print(f"Maddison: {len(maddison)} rows")
