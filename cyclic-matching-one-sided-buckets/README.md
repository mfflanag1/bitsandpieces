# Weakly stable cyclic matching with one common bucket ranking

For three equal sides with complete strict cyclic preferences, weakly stable matching exists for every group size when just one side ranks the next side in the same ordered buckets of size at most **three**. Strict preferences within each bucket may differ across agents; the other two sides are unrestricted. More generally, for d cyclic sides the same statement holds with bucket size at most d. A top-choice-cycle construction runs in O(d n²) time if buckets are given.

This is a restricted existence theorem, not a resolution of the unrestricted size-six question in [Atashbar, arXiv:2612.06382v1](https://arxiv.org/abs/2612.06382). Width four can defeat the proposed greedy policy; the exhibited width-four profile nevertheless has a stable matching.

    sha256sum -c SHA256SUMS
    node replay.cjs

The replay checks a genuine nine-cycle, a four-side 16-cycle, 64 reproducibly chosen calibration profiles, and all 12 contiguous-cut/completion cases of the width-four obstruction. The analytic proof, not the finite calibration, supplies the universal theorem.
