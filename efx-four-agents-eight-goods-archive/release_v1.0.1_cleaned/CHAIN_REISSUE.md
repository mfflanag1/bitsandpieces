# Re-issued audit hash chain (26 Nov 2026)

This copy of release `v1.0.1` (tag commit `a07e6c8`) had home-directory paths removed from 11 audit JSONs. That broke the SHA-256 chain inside `audits/`: files cite each other by hash, so `scripts/analyze_hall_witness_patterns.py` stopped with "witness/checkpoint hash mismatch". The author chose to re-issue the chain in this copy. **The public repository, its tag and its release assets were not modified**, and they still verify as published.

## How the chain is computed

Every link is the SHA-256 of the cited file's exact bytes (`hashlib.sha256(path.read_bytes())`). No canonical-JSON or self-hash is involved. The manifests are `sha256  relative/path` lines, sorted by path. Their paths use the proof bundle's layout (for example `literature/PUBLISHED_INPUT_AUDIT.json`), which is flattened into `audits/` here.

| Citing file (`audits/`) | Field or manifest line | Cites | Written by |
|---|---|---|---|
| `favorite-211.deletion-witnesses.json` | `checkpoint_sha256` | `favorite-211.shrunk.json` | `scripts/analyze_core_deletion_witnesses.py` |
| `favorite-211.structure.json` | `checkpoint_sha256` | `favorite-211.shrunk.json` | `scripts/analyze_shrunk_core.py` |
| `favorite-211.hall-patterns.json` | `checkpoint_sha256`, `witnesses_sha256` | `favorite-211.shrunk.json`, `favorite-211.deletion-witnesses.json` | `scripts/analyze_hall_witness_patterns.py` |
| `EIGHT_CELL_CPC_CERTIFICATES.json` | `semantic_binding_sha256`, `published_input_audit_sha256` | `semantic-binding.json`, `PUBLISHED_INPUT_AUDIT.json` | `scripts/finalize_cpc_certificates.py` |
| `EIGHT_CELL_CPC_MANIFEST.sha256` | 3 of 45 lines | the two files above, plus `EIGHT_CELL_CPC_CERTIFICATES.json` | `scripts/finalize_cpc_certificates.py` |
| `EFX48_END_TO_END_CERTIFICATE.json` | `direct_allocation_crosscheck.summary_sha256`, `published_inputs.audit_sha256`, `terminal_certificates.summary_sha256` | `DIRECT_ALLOCATION_CROSSCHECK.json`, `PUBLISHED_INPUT_AUDIT.json`, `EIGHT_CELL_CPC_CERTIFICATES.json` | `scripts/finalize_efx48_end_to_end.py` |
| `EFX48_END_TO_END_MANIFEST.sha256` | 6 of 73 lines | the end-to-end certificate, both CPC files above, `DIRECT_ALLOCATION_CROSSCHECK.json`, `semantic-binding.json`, `PUBLISHED_INPUT_AUDIT.json` | `scripts/finalize_efx48_end_to_end.py` |
| `EFX48_CLEAN_SOURCE_REPLAY.json` | `end_to_end_manifest.manifest_sha256` | `EFX48_END_TO_END_MANIFEST.sha256` | `scripts/replay_efx48_clean_source.py` |

These links were found by searching every `audits/` file for the v1.0.1 hash of every other `audits/` file. No other file in the tag cites these hashes, except `review/CORE_200_STRUCTURE.md`, which is at the tag only and still names the original hashes. All other recorded hashes are left as published. They cite formulas, CPC proofs, tools, Lean sources and papers, none of which changed.

**Re-issue order** (each file after everything it cites):
1. The path-only leaves: `favorite-211.shrunk.json`, `semantic-binding.json`, `PUBLISHED_INPUT_AUDIT.json` and `DIRECT_ALLOCATION_CROSSCHECK.json`. The other three cleaned leaves are cited by nothing.
2. `favorite-211.deletion-witnesses.json`, `favorite-211.structure.json` and `EIGHT_CELL_CPC_CERTIFICATES.json`.
3. `favorite-211.hall-patterns.json`, `EIGHT_CELL_CPC_MANIFEST.sha256` and `EFX48_END_TO_END_CERTIFICATE.json`.
4. `EFX48_END_TO_END_MANIFEST.sha256`.
5. `EFX48_CLEAN_SOURCE_REPLAY.json`.

At each step, the cited file's v1.0.1 hash string was replaced by its new hash. Each such string occurred exactly once per citing file, and nothing else in the file was touched. In total, 22 recorded hashes were updated.

## The exact path substitution

`/Users/<user>/projects/economics-research/game-theory/` → `<workspace>/`. This was applied as a plain byte replacement of that literal prefix, where `<user>` is the author's account name. There were 33 occurrences in 11 files, and nothing else was edited. Each file still parses as JSON.

## Original and cleaned SHA-256

The original column is computed from `git archive v1.0.1`. For every file cited by a manifest, it matches the hash the tag's own manifests record. In the last two columns, "Paths" counts the path substitutions and "Hashes" counts the recorded hashes updated.

| File | v1.0.1 SHA-256 | Cleaned SHA-256 | Paths | Hashes |
|---|---|---|---|---|
| `audits/cpc-relocation-audit.json` | `033d22dbeada9121f0a959b51024273c4a25a1e1947048557f201af3796d3865` | `033d22dbeada9121f0a959b51024273c4a25a1e1947048557f201af3796d3865` | 0 | 0 |
| `audits/DIRECT_ALLOCATION_CROSSCHECK.json` | `659286580d5e2154bd804f9429429eff12fe806a12728d89b50ffe2c7b6eafaa` | `14668b4c45badc3ffa91f7596f083d7b5a28cbc43a5a741b3050a2986c49715b` | 1 | 0 |
| `audits/EFX48_CLEAN_SOURCE_FULL_ETHOS_REPLAY.json` | `a784115a5ccba9cdc85b0136f09b358cbec68f96fc1229bab4a21a32e2d81d72` | `6b772044044424935a9085473045d96ee55df299c42264645c7347a7254286ec` | 2 | 0 |
| `audits/EFX48_CLEAN_SOURCE_REPLAY.json` | `de7d5e87efff3ce35c19ea7d0853d15cde6a5e11862e2c16b2ec23a0c70de0ce` | `c11356f955c2561cf4cd4a3cba0f233da1e57f8d364fe8e735f7597e4541afe2` | 2 | 1 |
| `audits/EFX48_END_TO_END_CERTIFICATE.json` | `cb792e9e09d285f20b52aa2929f7359843a8e3f1c64f194e024c96d00c604b97` | `e8453618ede1865ce1bc9d66c3748040ef072a84cda826152c334d57978a2497` | 0 | 3 |
| `audits/EFX48_END_TO_END_MANIFEST.sha256` | `7e291725fcda28c0e08e0eff4957a1aeac5945c14c97a281eb40129c8051c485` | `d9cb481ac005005c7e618e7336874cdb4decc7eed23e4fc3bb4bc6af769374f4` | 0 | 6 |
| `audits/EIGHT_CELL_CPC_CERTIFICATES.json` | `61b5d7e302c1791b8bcc48630ce01f70fa6061467ecc01df45b053f5d7bf8a76` | `47031ee4ba25aac14eec0e49be6c19a1dcea351fc33b890f2fbb1bb4d37d1143` | 0 | 2 |
| `audits/EIGHT_CELL_CPC_MANIFEST.sha256` | `df028df29c9becd25afa71d6a59bcaefdc52c8e1cbc758ff91d0732ea867ad27` | `0a1fb624739620f27faadbd518fc44c639b4f5175c91a854d16fe96d7971b0f3` | 0 | 3 |
| `audits/favorite-211.deletion-witnesses.json` | `d75eb10d61cb3c89e34af46fd58df40b12c749e98a58ed65f54e096741d7fc2f` | `cfbeb790cf9db05bc7e6cd71aaf8712bc787ac73b547ab88c882ba7c9069e795` | 1 | 1 |
| `audits/favorite-211.hall-patterns.json` | `62bd2bfbe11b6114cc6e4696038c7ffd0d4b010f64ef310e94f82ef9ddc50e89` | `f5771cfdc0496bfb65f751829b3a3737e0b8492e133f74370dfae207a81d5889` | 2 | 2 |
| `audits/favorite-211.shrunk.certificate.json` | `4d8df6cc15470fba59dc11dde7269d1883a923db9414ce118505e18b0f70e6da` | `317d14025adaf3f4481dc751d0f569be95fd172a9c9de4dfcbfedc5f3523d0bd` | 10 | 0 |
| `audits/favorite-211.shrunk.json` | `df6d0e38fa7669de2f507fe81f94854c6119e8e151fe0627d153e49db0f88f41` | `235e3f379442fa54d9c7cd836bc10ef7974625559c32462ecb5a630afc4e5233` | 2 | 0 |
| `audits/favorite-211.structure.json` | `5f5bb1fc9fdc8b3e5a62abbb9a98eabd01ac3c8369e319ccdf90ac7d30dd7e41` | `0ff06220b01939c1ccc5944b048e9f3d9c20f9fcb862ca3ceb0db78f6a4aff68` | 2 | 1 |
| `audits/formula-cpc-assumption-audit.json` | `105946978e75ef17db0932e7de64e659636a18af6b3f78728dee1f3e9f110e4e` | `105946978e75ef17db0932e7de64e659636a18af6b3f78728dee1f3e9f110e4e` | 0 | 0 |
| `audits/PUBLISHED_INPUT_AUDIT.json` | `25c3aa2335d215fc017fba31cc02e279d291c1de9d16d5b92b2975144fcbd559` | `d6bc7ba0922193939028f628861423b4a221dc9fa3c3d891e52ca2c05f1a6862` | 1 | 0 |
| `audits/relocated-ethos-replay.json` | `fa7364051ad416d2d2c6bfdc72c1964c03a87624f6d08a14b85cf454c7c54f58` | `fdf0eb2ce10b27e583d150670db918f72edff044276c568f2435d1ebff3d2d3e` | 1 | 0 |
| `audits/semantic-binding.json` | `8bf9c065eb671b16c8b6c0ac3ec0a3dacd70073c77b8cd0d8bde8764305e5ef4` | `7875f9234596063a1d72066c2f933b783c4ba85d86f13f5eaf2257a4c1517650` | 9 | 0 |

Outside `audits/`, some files also differ from the tag, for reasons recorded in `../CLEANING_NOTES.md` and not part of the chain:
- `README.md`: a top note, and `review/` links now point to the tag;
- `paper/submission.tex` and `paper/submission.pdf`: the byline and four reworded phrases; renamed `paper/paper.tex` and `paper/paper.pdf`;
- `release/RELEASE_NOTES.md`: two phrases describing the paper reworded;
- added files: `LICENSE`, this file and `verify_chain_reissue.py`.

`scripts/` and `formal/` are byte-identical to the tag; in `release/`, `SHA256SUMS` is identical and `RELEASE_NOTES.md` differs only in the two phrases above.

## Scientific content is unchanged

Every byte that differs from v1.0.1 inside `audits/` is one of two things:
- the path prefix above;
- a recorded SHA-256 of another `audits/` file that changed only because of that prefix.

No count, verdict, status, timing, formula hash, CPC proof hash, tool hash, Lean source or script changed. The eight terminal formulas and CPC proofs are untouched in the release bundle. The Hall-pattern audit re-run on this copy reproduces the published figures: 34 deletion witnesses, 4,386 obstructed graphs and 426 distinct graphs. The mathematical claim, its conditional status and its trust boundary are exactly those of v1.0.1.

## How to verify

**Against this copy.** Run from this directory, with Python 3.10 or later:

```sh
python3 verify_chain_reissue.py
python3 scripts/analyze_hall_witness_patterns.py \
  --witnesses audits/favorite-211.deletion-witnesses.json \
  --output /tmp/favorite-211.hall-patterns.json
```

The first command recomputes the SHA-256 of every `audits/` file and compares it with the table above. It also checks every recorded link in the chain table, plus each manifest line whose file is present here (3 of 45 and 6 of 73; the other lines name bundle-only files). Finally, it confirms that no superseded v1.0.1 hash is still cited. The second command must exit 0 and report 34 / 4,386 / 426. Its output equals `audits/favorite-211.hall-patterns.json` except for the two input-path strings, which the script fills in with wherever it is run.

**Against the original release.** Use an untouched v1.0.1 tree:

```sh
git clone https://github.com/mfflanag1/efx48-hybrid-proof && cd efx48-hybrid-proof
git archive v1.0.1 | (mkdir -p /tmp/efx48-v1.0.1 && tar -x -C /tmp/efx48-v1.0.1)
cd /path/to/release_v1.0.1_cleaned
python3 verify_chain_reissue.py --original /tmp/efx48-v1.0.1
```

This checks three things:
- each v1.0.1 audit file has the original hash in the table;
- applying the path substitution and the old-to-new hash replacements to it gives this copy's file byte for byte;
- `scripts/` and `formal/` are identical.

The original chain still closes on the tag: run the same `analyze_hall_witness_patterns.py` command inside `/tmp/efx48-v1.0.1`.

The proof bundle (`efx48-proof-assets-v1.0.1.tar.zst`) is unchanged. Verify it against `release/SHA256SUMS` and its own `MANIFEST.sha256`, as the main README describes.

## Limits

- The two manifests here now describe the cleaned audit files. Their 3 + 6 re-issued lines therefore do **not** match the copies inside the original proof bundle, which still contain the home paths. To verify the bundle, use the manifests from the tag.
- The scripts that need the 1.67 GB bundle or cvc5/Ethos were not re-run for this re-issue: the formula semantics, formula-to-CPC, CPC relocation and Ethos replay audits, plus the `finalize_*` scripts. They read bundle files, not the cleaned `audits/` files, so the re-issue does not affect them.
- `analyze_shrunk_core.py` and `analyze_core_deletion_witnesses.py` read a source file (`partition-favorite-211-core2-result.json`) by its recorded absolute path. That file was never shipped in the release, so neither script runs from the release alone, on the tag or here.

Re-issue prepared with AI assistance (Claude) under the author's direction; this is a mechanical re-hash, not a new review.
