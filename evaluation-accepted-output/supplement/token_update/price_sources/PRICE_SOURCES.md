# Price sources for `price_table.csv`

All pages were fetched on 11 November 2026 by plain HTTP GET. Hashes are SHA-256 values of the body as
received (archived pages: the decoded body). The pages themselves are not redistributed. Short excerpts of
the three archived pages, enough to show each price used, are in `ARCHIVED_PAGE_EXCERPTS.txt`.

| Prices used for | URL | Date of content | SHA-256 |
|---|---|---|---|
| Claude Opus 3; Sonnet 3.5; Sonnet 3.7; Opus 4; Opus 4.1 | http://web.archive.org/web/20250916142058id_/https://docs.anthropic.com/en/docs/about-claude/pricing | archive capture 2025-09-16 | 5911496d17c44251d9d55c37664a140a835f78c3bac50ef19a15e7c6419037e7 |
| Claude Opus 4.5; Opus 4.6 | https://platform.claude.com/docs/en/about-claude/pricing.md | accessed 2026-11-11 | a94bce7294d5b8e8c5f2b15e7d33b47b4a0c25e3862c871dc0608f21f0a339ec |
| gemini-3-pro-preview | http://web.archive.org/web/20251129130129id_/https://ai.google.dev/gemini-api/docs/pricing | archive capture 2025-11-29 | 2fde574c120d5f219833c15be878a2b9599b19c5a896736ad672afbbb344e6f1 |
| gpt-4-32k (GPT-4 0314, calibration); gpt-4-1106-preview; gpt-4-turbo-2024-04-09 | http://web.archive.org/web/20240601003526id_/https://openai.com/api/pricing/ | archive capture June 2024 (nearest capture served) | 98b8451b9c197be8baa2f306034ea2f0caefe1785440e6d4804e1d8dd5d66b92 |
| gpt-4-turbo (cross-check) | https://developers.openai.com/api/docs/models/gpt-4-turbo.md | accessed 2026-11-11 | 3a6c5712d199feac06ac5a36d153c5d03ddbcd3b431e33c68cb42d5d966c8800 |
| gpt-4o | https://developers.openai.com/api/docs/models/gpt-4o.md | accessed 2026-11-11 | 22950725c1d75a0098d1c5f046f10c946ffdd41e76d37d14b44e80a6dab8abee |
| gpt-5-2025-08-07 | https://developers.openai.com/api/docs/models/gpt-5.md | accessed 2026-11-11 | 9a43b63c9b63dfc74104eba1739f72dabb8ac7a5b8d697e88aa1466f96092059 |
| gpt-5.1-codex-max | https://developers.openai.com/api/docs/models/gpt-5.1-codex-max.md | accessed 2026-11-11 | 2fcf16af6e06c9e6902f826d62bc2fe7569ee7226f52d2041200e570b207eac0 |
| gpt-5.2 | https://developers.openai.com/api/docs/models/gpt-5.2.md | accessed 2026-11-11 | 4f0a82d85589c75952cdd147a9bf98a66b14fac309ab678983b27b8afcba3b0e |
| gpt-5.3-codex | https://developers.openai.com/api/docs/models/gpt-5.3-codex.md | accessed 2026-11-11 | 18a6039b6e2617159b8358670ce40a62346c9206bf9125a745571ed0e794204b |
| o1-2024-12-17 | https://developers.openai.com/api/docs/models/o1.md | accessed 2026-11-11 | 4691931cc034f2e001c0edb4347deb3e8d4d2358cc516e2b417e688ec9237105 |
| o1-preview (calibration) | https://developers.openai.com/api/docs/models/o1-preview.md | accessed 2026-11-11 | 435a657bc9da2465314186a1b15d1dea296e21234ab0ac3a1f2acca7fccd1c86 |
| o3-2025-04-16 | https://developers.openai.com/api/docs/models/o3.md | accessed 2026-11-11 | f2b10b35cc27286cbee11155c1d0cb1b48262b4600ee0037ece376bd4d692615 |

**Caveats.**
- Current pages give the price on the access date. I found no record of a change between the METR run dates
  (September 2025 to February 2026) and that date, but I could not check an archive for each run date: the
  OpenAI pricing page is rendered client-side, and its archive captures contain no prices.
- GPT-4o is priced at the `gpt-4o` alias, which pointed to the 2024-08-06 snapshot at the run dates. The
  2024-05-13 snapshot was $5 / $15 (June 2024 capture above).
- Gemini 3 Pro has a higher rate for prompts over 200k tokens; the output-price scenario uses it.
