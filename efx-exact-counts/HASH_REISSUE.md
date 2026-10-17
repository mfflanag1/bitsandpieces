# Hash re-issue for the CaDiCaL solve log (26 Nov 2026)

File: `reproduction/repro/countcegar_k4/certificates/cadical-1.9.5.solve.log`.

Changes to the log, in order:
1. Before 26 Nov: absolute local paths were stripped (see `README.md`, "Other changes from the Zenodo package").
2. 26 Nov: one substitution in line 8 (the banner's `uname` line), the machine's hostname replaced by `<host>`:
   `c Sun Jul 26 08:24:04 CDT 2026 Darwin <host> 25.3.0 arm64`.
   Nothing else in the file changed.

| Version | Bytes | SHA-256 |
|---|---|---|
| Original (Zenodo package; recorded in the manifests until 26 Nov) | 71,647 | `0db0ac91a010f0a7a1fd62b953c76042ae9d40316751a7d5026d4eddcec5e219` |
| After path stripping | 71,467 | `a0d1568f8ff03d2a1bdac1cb4d3a82e9a64af0fb360c89d333f9280d1d9b2c41` |
| This copy (paths stripped, hostname redacted) | 71,447 | `c2d039b8656cb3425193e18c01de889fc8884993915e19988c3d7890c4fb246b` |

Re-issued records (bytes and SHA-256 of the log, then of each citing file):

| File | Field changed | Old SHA-256 of the file | New SHA-256 of the file |
|---|---|---|---|
| `reproduction/repro/countcegar_k4/certificates/DRAT_CERTIFICATE.json` | `solver.log` bytes and sha256 | `143a700841208414853239707e73042e9deb281c18d15ef6987e21c6562ec4a3` | `d9e70fb61cadb8aef695d7c6631be9893db673267fc720d936b37b9077708388` |
| `reproduction/repro/countcegar_k4/MANIFEST.json` | the log's entry; the `DRAT_CERTIFICATE.json` entry | `06ff861d9b61e5218eb10038f9e34b347d51d61b6f3a88ea200eba473c5532fa` | `77cb151fd75fc619323e3b6b1990326cc7e6304b966d23da0b4846216769f85a` |

No other file in this folder records the hash of the log, of `DRAT_CERTIFICATE.json` or of `MANIFEST.json`. After the re-issue, every `MANIFEST.json` entry whose file is shipped matches, except the two path-stripped result files listed in `README.md` (`results/countcegar_slot_boundary.json`, `results/countcegar_K4_reconstructed.json`), whose recorded hashes were left as they were. The log is solver provenance only; the DRAT proof, the CNF and the checker log are unchanged.
