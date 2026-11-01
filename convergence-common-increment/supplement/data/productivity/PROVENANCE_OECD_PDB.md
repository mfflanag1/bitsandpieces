# OECD Productivity Database levels (oecd_pdb_levels.csv)

- Source: OECD SDMX archive endpoint, dataflow `OECD.SDD.TPS,DSD_PDB@DF_PDB_LV,1.0`
  ("Productivity levels").
- Retrieval URL:
  `https://sdmx.oecd.org/archive/rest/data/OECD.SDD.TPS,DSD_PDB@DF_PDB_LV,1.0/all?startPeriod=1970&format=csvfilewithlabels`
- Retrieved: 2026-08-08 by automated download. The current (non-archive) OECD
  SDMX endpoint lists this dataflow as an external reference to the archive
  service; the archive URL is authoritative for this vintage.
- Contents: annual productivity levels for 44 reference areas (including the
  OECD, EA20, and EU27_2020 aggregates, which must be excluded from
  cross-country regressions), 1970-2024. Measures include GDP per hour worked
  (`GDPHRS`), GDP per person employed (`GDPEMP`), GDP per capita (`GDPPOP`),
  GDP, employment, population, and hours, in national currency and USD PPP,
  at current (`V`) and constant (`Q`) prices.
- Known coverage limits observed at download time: hour-based measures are
  effectively available from 1995 (only the United States earlier);
  constant-PPP GDP per person employed covers 13-14 countries at 1970-1979
  endpoints and 43+ from 1995.
- Used by: `notebooks/59_convergence_independent_replication.py`.
