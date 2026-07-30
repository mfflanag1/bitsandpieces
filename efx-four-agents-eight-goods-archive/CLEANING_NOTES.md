# Cleaning notes for `release_v1.0.1_cleaned/` (26 Nov 2026)

Source: `git archive v1.0.1` of the local checkout of github.com/mfflanag1/efx48-hybrid-proof (tag commit `a07e6c8233a351bd604c5b3db65d0cb87ba5ff09`; working tree clean). The public repository and its releases were not modified.

Copied: `README.md`, `formal/efx48/` (Lean sources, `AxiomAudit.lean`, lakefile, manifest, toolchain; no `.lake/`), `scripts/`, `audits/`, `paper/`, `release/`. Left out: `review/` (internal review notes, at the tag) and the release assets (`efx48-proof-assets-v1.0.1.tar.zst`, 152.8 MB compressed, 1.67 GB of CPC proofs; links and hashes in `README.md`).

## Changes

1. Added `LICENSE` (code MIT; text and data CC BY 4.0).
2. Replaced the prefix `/Users/<user>/projects/economics-research/game-theory/` by `<workspace>/` in the 11 audit JSONs that contained it (33 occurrences). Each file still parses as JSON. No other file in the tag contains a home path. (The staging index said 12 files; the tag has 11.) Because the bytes changed, these files no longer match `audits/EFX48_END_TO_END_MANIFEST.sha256` or `audits/EIGHT_CELL_CPC_MANIFEST.sha256` where they are listed; the release-tag originals do. These manifests have since been re-issued in the copy; see `release_v1.0.1_cleaned/CHAIN_REISSUE.md`.
3. Paper: the placeholder byline replaced by "Maxwell Flanagan" with an AI-use footnote, and four phrases reworded (the artifact list and the checklist appendix). The files were renamed from `paper/submission.tex`/`.pdf` to `paper/paper.tex`/`.pdf`, and the PDF was rebuilt. `release/RELEASE_NOTES.md`: two phrases describing the paper reworded (the asset file name is unchanged). The released PDF asset (SHA-256 `7dd3f157…c88d`) is unchanged on GitHub.
4. `README.md`: a note at the top describing this copy; relative links into `review/` now point to the files at tag v1.0.1.

## Consequence: the hash chain inside `audits/` had to be re-issued

**Update, 26 Nov 2026: superseded.** The chain was re-issued in the copy, and it closes again. Full details, final hashes and verification steps are in `release_v1.0.1_cleaned/CHAIN_REISSUE.md`. The section and table below record the intermediate state after path cleaning only. For four files (`favorite-211.deletion-witnesses.json`, `favorite-211.hall-patterns.json`, `favorite-211.structure.json`, `EFX48_CLEAN_SOURCE_REPLAY.json`), the "this copy" hashes below are no longer current.

The audit files cite each other by SHA-256. Seven of the cleaned files are cited elsewhere in the chain:

| Cleaned file | Its tag hash is recorded in |
|---|---|
| `favorite-211.shrunk.json` | `favorite-211.structure.json`, `favorite-211.deletion-witnesses.json`, `favorite-211.hall-patterns.json` |
| `favorite-211.deletion-witnesses.json` | `favorite-211.hall-patterns.json` |
| `semantic-binding.json` | `EIGHT_CELL_CPC_CERTIFICATES.json`, both manifests |
| `PUBLISHED_INPUT_AUDIT.json` | `EFX48_END_TO_END_CERTIFICATE.json`, `EIGHT_CELL_CPC_CERTIFICATES.json`, both manifests |
| `DIRECT_ALLOCATION_CROSSCHECK.json` | `EFX48_END_TO_END_CERTIFICATE.json`, end-to-end manifest |

These recorded hashes were **not** rewritten (that would mean re-issuing the certificates). So scripts that check the chain fail on this copy. Tested 26 Nov 2026: `scripts/analyze_hall_witness_patterns.py --witnesses audits/favorite-211.deletion-witnesses.json` stops with "witness/checkpoint hash mismatch" here, while on an unmodified `git archive v1.0.1` copy it runs and reproduces the published counts (34 deletion witnesses, 4,386 obstructed graphs, 426 distinct graphs). **To verify the chain, use the public tag.** The scripts write absolute input paths into their outputs, which is how the home paths got into the release.

## Audit JSONs: SHA-256 at the tag and in this copy

| File | v1.0.1 tag | this copy |
|---|---|---|
| `audits/DIRECT_ALLOCATION_CROSSCHECK.json` | `659286580d5e2154bd804f9429429eff12fe806a12728d89b50ffe2c7b6eafaa` | `14668b4c45badc3ffa91f7596f083d7b5a28cbc43a5a741b3050a2986c49715b` |
| `audits/EFX48_CLEAN_SOURCE_FULL_ETHOS_REPLAY.json` | `a784115a5ccba9cdc85b0136f09b358cbec68f96fc1229bab4a21a32e2d81d72` | `6b772044044424935a9085473045d96ee55df299c42264645c7347a7254286ec` |
| `audits/EFX48_CLEAN_SOURCE_REPLAY.json` | `de7d5e87efff3ce35c19ea7d0853d15cde6a5e11862e2c16b2ec23a0c70de0ce` | `cd6511c2245e8d66055473b572528f17f4eb7fe934cc1d67b29a7377e9c3e812` |
| `audits/favorite-211.deletion-witnesses.json` | `d75eb10d61cb3c89e34af46fd58df40b12c749e98a58ed65f54e096741d7fc2f` | `0c1cca74971a7d576495b8fa24b22e5343a397aa0084172ac0f4097d1ace2e8a` |
| `audits/favorite-211.hall-patterns.json` | `62bd2bfbe11b6114cc6e4696038c7ffd0d4b010f64ef310e94f82ef9ddc50e89` | `37f564e61b24b6bc0ea0980714933c4d6ad5593e8a4c523700e2a004be86f420` |
| `audits/favorite-211.shrunk.certificate.json` | `4d8df6cc15470fba59dc11dde7269d1883a923db9414ce118505e18b0f70e6da` | `317d14025adaf3f4481dc751d0f569be95fd172a9c9de4dfcbfedc5f3523d0bd` |
| `audits/favorite-211.shrunk.json` | `df6d0e38fa7669de2f507fe81f94854c6119e8e151fe0627d153e49db0f88f41` | `235e3f379442fa54d9c7cd836bc10ef7974625559c32462ecb5a630afc4e5233` |
| `audits/favorite-211.structure.json` | `5f5bb1fc9fdc8b3e5a62abbb9a98eabd01ac3c8369e319ccdf90ac7d30dd7e41` | `9958f5980e365998a931a0633f5d285ccc1daae2120e13d3b82fbe55bb3cb4fc` |
| `audits/PUBLISHED_INPUT_AUDIT.json` | `25c3aa2335d215fc017fba31cc02e279d291c1de9d16d5b92b2975144fcbd559` | `d6bc7ba0922193939028f628861423b4a221dc9fa3c3d891e52ca2c05f1a6862` |
| `audits/relocated-ethos-replay.json` | `fa7364051ad416d2d2c6bfdc72c1964c03a87624f6d08a14b85cf454c7c54f58` | `fdf0eb2ce10b27e583d150670db918f72edff044276c568f2435d1ebff3d2d3e` |
| `audits/semantic-binding.json` | `8bf9c065eb671b16c8b6c0ac3ec0a3dacd70073c77b8cd0d8bde8764305e5ef4` | `7875f9234596063a1d72066c2f933b783c4ba85d86f13f5eaf2257a4c1517650` |
