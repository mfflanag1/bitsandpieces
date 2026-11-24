# Pre-registration record for the Fernald-vintage test

The real-time TFP test (note §4) was pre-registered twice, independently, before any additive/geometric statistic was computed on a TFP vintage:

| Side | Written (UTC) | SHA-256 of PREREGISTRATION.md |
|---|---|---|
| Establish (Claude) | 2026-11-24 04:10 | `2c3c9cea13f19f223ce5865e400246a3b53fe5ce80f020c1780529e838e19d92` |
| Challenge (Codex) | 2026-11-24 04:07 | `806950d2e0f26032331e4369fcec54de3e1fd22e955f98bb97c40a8ed8951a50` |

The two pre-registration files are not included, because they contain local file paths. Changing those paths would change the hashes. The author holds the originals.

## The registered rule

The rule uses h = 10, a minimum of 30 training observations, prior 0.10 on A and tempering 0.25. It applies to the expanding window, over 96 vintages, with the final vintage dated 2025-03-07.

- **OPEN** if any of the following holds:
  - R_final < 0;
  - #{R < 0} ≥ 32;
  - #{|D| ≥ 8.79} ≥ 10;
  - #{sign R ≠ sign L} ≥ 10.
- **CLOSE** (record as a robustness note) if all of the following hold:
  - #{R > 0} ≥ 87, including the final vintage;
  - median |D| < 2;
  - max |D| < 8.79.
- **OTHERWISE**, run the utilisation-adjusted secondary.

**Outcome: CLOSE**, on both sides. The two adapters produced tables identical to 0.0. A model referee (run 9e774739) confirmed the result.

The rule was not applied to anything after that. The scale correction (note §3) and every result in this folder for output per hour and the sectoral panel were not pre-registered. The corrected scorer also meets every CLOSE condition (`fernald_summary.json`).
