# Online PROP1 with known maximum item values: two-agent bounds

The deterministic two-agent guarantee is at least 2 log(3/2)/log 3 ≈ 0.73814 and at most 22895/25440 ≈ 0.89996. The lower bound holds for arbitrary nonnegative additive values and no known horizon. The upper certificate uses exact announced maxima 1 and a fixed 106-good horizon; it applies even if the horizon is revealed. The exact optimum remains open.

- PROOF.md: statement, source comparison, analytic lower bound and exact upper recurrence.
- replay-full.cjs: all grid actions with no optimizing shortcut.
- replay-fast.cjs: independently checkable optimized frontier, followed by the same certificate.
- INDEPENDENT_AUDIT.md: scope and corroboration.

```sh
sha256sum -c SHA256SUMS
node replay-full.cjs
node replay-fast.cjs
```

Both replays end with main frontier [311,312] and secondary frontier [357,379]. The faster replay prints 6,048 intersection unit tests first. Node 18 or newer is sufficient. No dependencies beyond Node are needed.
