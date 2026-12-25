# Fixed-r continued fractions: sharp odd count and two-factor obstructions
Private review candidate. No publication or priority claim. Source Skarka–Turek, arXiv:2612.39172v1 §5 third bullet (https://arxiv.org/html/2612.39172v1). Their other results and Astels' standard thickness criterion credited in THEOREM.md; independent full proof review passed. Exact minimal odd-r universal summand count r²+2r, finite free-digit bound 40r², same sufficient even-r count (not necessarily minimal); two infinite summands never universal for any parity combination r≥2; mixed product 2 impossible for positive factors r≥3 and arbitrary signs r≥5. No finite-CF negative claims. No general fixed-r classification.

Verify:
```sh
sha256sum -c SHA256SUMS
python3 replay.py
```
Replay uses only Python standard library and rational interval arithmetic, corroborates finite fixtures; the manuscript provides the universal analytic proofs.
