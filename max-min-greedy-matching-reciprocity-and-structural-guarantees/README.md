# Structural max-min greedy matching guarantees
Private review candidate. Source Eden–Feige–Feldman ToC 2022; Rakhmatullin (Waterloo 2024) general 5/9 lower credited; general 2/3 problem unresolved. Proofs independently audited.
- Acyclic asymmetric perfect-pair digraph guarantees 2/3; supplied feedback vertex set and backward-arc matching parameter refine it.
- Reciprocal underlying bipartite graph guarantees sharp 3/4.
- Exact value for one-sided degree≤2 and arbitrary-degree tree/unicyclic components, plus SCC composition and exact complete-forward C6 block synergy.
- No general worst adversary algorithm or general 2/3 theorem. Source C6 upper known.

Verify using Python standard library:
```sh
sha256sum -c SHA256SUMS
python3 replay.py
```
The script is exact small fixture corroboration (not exhaustive graph census); analytic proofs establish all stated scope.
