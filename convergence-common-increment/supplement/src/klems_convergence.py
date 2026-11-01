"""EU KLEMS TFP panel construction for the convergence-denominator replication.

The paper's PWT estimates anchor each country's time path to cross-country
comparable ``ctfp`` at the window start and grow it with ``rtfpna``.  This
module rebuilds the same object with the growth path replaced by the EU KLEMS
& INTANProd value-added TFP index (``VATFP_I``), so the replication varies the
growth-measurement architecture while holding the level anchor fixed.
"""

from pathlib import Path

import pandas as pd

DATA_DIR = Path(__file__).resolve().parents[1] / "data"
KLEMS_FILE = DATA_DIR / "euklems" / "growth_accounts.csv"
KLEMS_CACHE = DATA_DIR / "euklems" / "vatfp_aggregates.csv"

# EU KLEMS geo codes to PWT ISO3 codes.  Aggregate rows (EU11, EU12, EU27,
# EU27_2020) are intentionally absent.
GEO_TO_ISO3 = {
    "AT": "AUT", "BE": "BEL", "BG": "BGR", "CY": "CYP", "CZ": "CZE",
    "DE": "DEU", "DK": "DNK", "EE": "EST", "EL": "GRC", "ES": "ESP",
    "FI": "FIN", "FR": "FRA", "HR": "HRV", "HU": "HUN", "IE": "IRL",
    "IT": "ITA", "JP": "JPN", "LT": "LTU", "LU": "LUX", "LV": "LVA",
    "MT": "MLT", "NL": "NLD", "PL": "POL", "PT": "PRT", "RO": "ROU",
    "SE": "SWE", "SI": "SVN", "SK": "SVK", "UK": "GBR", "US": "USA",
}


def load_klems_tfp(
    filepath: Path | None = None,
    cache: Path | None = None,
    force: bool = False,
) -> pd.DataFrame:
    """Load the VATFP_I index for the TOT and MARKT aggregates.

    Returns columns: sector ('TOT'/'MARKT'), country (ISO3), year, tfp.
    The 205 MB source file is filtered once and cached beside it.
    """

    filepath = KLEMS_FILE if filepath is None else filepath
    cache = KLEMS_CACHE if cache is None else cache
    if cache.exists() and not force:
        return pd.read_csv(cache)

    chunks = []
    for chunk in pd.read_csv(
        filepath,
        usecols=["nace_r2_code", "geo_code", "year", "var", "value"],
        chunksize=2_000_000,
    ):
        mask = chunk["var"].eq("VATFP_I") & chunk["nace_r2_code"].isin(
            ["TOT", "MARKT"]
        )
        chunks.append(chunk.loc[mask])
    tfp = pd.concat(chunks, ignore_index=True)
    tfp["country"] = tfp["geo_code"].map(GEO_TO_ISO3)
    tfp = tfp.dropna(subset=["country", "value"])
    tfp = tfp.rename(columns={"nace_r2_code": "sector", "value": "tfp"})
    tfp = tfp[["sector", "country", "year", "tfp"]].sort_values(
        ["sector", "country", "year"]
    )
    tfp.to_csv(cache, index=False)
    return tfp.reset_index(drop=True)


def build_anchored_panel(
    klems: pd.DataFrame,
    pwt: pd.DataFrame,
    sector: str,
    start_year: int,
    anchor_column: str = "tfp_cross",
) -> pd.DataFrame:
    """Attach the PWT start-year level anchor to the KLEMS growth path.

    Returns a panel with country, year, tfp (KLEMS index) and tfp_cross
    (PWT anchor level repeated within country), ready for
    ``convergence_denominator.bridge_pwt_levels``.
    """

    path = klems.loc[klems["sector"].eq(sector), ["country", "year", "tfp"]]
    anchors = pwt.loc[
        pwt["year"].eq(start_year), ["country", anchor_column]
    ].dropna()
    if anchor_column != "tfp_cross":
        anchors = anchors.rename(columns={anchor_column: "tfp_cross"})
    merged = path.merge(anchors, on="country", how="inner")
    return merged.sort_values(["country", "year"]).reset_index(drop=True)
