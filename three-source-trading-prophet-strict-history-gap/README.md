# Three-source trading-prophet strict history gap

Status: private mathematical proof, independently root-audited PASS; no public publication or PR.

Primary source: Matthew Schaller, *Trading Prophets under Downward-Closed Constraints*, arXiv:2612.39816v1, Theorem 6.1 and Proposition 6.2. The prior sharp current-price bound 3/8 and full-history interval [7/16,(2√2−1)/4] are credited. The exact full-history ratio is explicitly open in the source.

New theorem: full-history lower bound 513/1172 = 7/16+1/4688, from posterior variance stability and a quantitative lower bound on second-interval conditional-mean distance. The prior upper bound remains unchanged. This is a strict partial improvement, not exact solution. Abstract one-stock, three known independent integrable price sources in hidden uniformly random order; no practical financial advice.

Replay: node replay.js (Node 18+, no dependencies). Exact rational checks on all triples of three-point laws with denominator 3; supporting evidence only. SHA256SUMS checks the four substantive files.
