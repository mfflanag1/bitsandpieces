# Lean statements: chores leftovers

Lean 4.32.1 with Mathlib v4.32.1. Build with `lake build`, then run `lake env lean AxiomCheckChores.lean`.

## The 4 × 10 instance (`ResultsEfx/Chores410/`)

| Lean name | Mathematics |
|---|---|
| `MChores410 : Fin 4 → Fin 10 → ℕ` | The cost matrix. Agents 0 and 1 are type I; agents 2 and 3 are type II. Chores g0–g2 are H (12, 12); g3–g5 are B (1 for type I, 8 for type II); g6–g8 are C (8, 1); g9 is D (7, 7). |
| `chores410_costs` | Every cost is in 1..12. |
| `all_bad_Chores410` | A Boolean check over all 4^10 owner lists. For each list, some i ≠ j and some e ∈ X_i have residual r = c_i(X_i) − c_i(e) > 0 with 15·c_i(X_j) ≤ 14·r. |
| `chores410_no_alphaEFX_below : ∀ α : ℚ, α < 15/14 → ∀ A, ¬ IsAlphaEFXChores MChores410 α A` | No allocation is α-EFX for any α < 15/14. |
| `chores410_no_EFX : ∀ A, ¬ IsEFXChores MChores410 A` | The instance has no EFX allocation. |
| `A0Chores410`, `chores410_alphaEFX_attained` | The allocation ({B,C,D}, {H,B,B}, {H,C}, {H,C}) is 15/14-EFX. So the optimal EFX factor is exactly 15/14, as a minimum over allocations. |

The count of 432 allocations attaining the optimum is **not** in Lean; it is checked in Python only.

## Active-boundary counting step (`ResultsEfx/ActiveBoundary.lean`, namespace `EFXBoundary`)

The file is copied unchanged from the bi-valued campaign. It imports only `Std`.

| Lean name | Mathematics |
|---|---|
| `Counts`, `size`, `cost p q s = q·cheap + p·expensive` | A bundle seen by one observer: how many of its chores are cheap and how many expensive, with costs scaled from (1, p/q) to (q, p). |
| `active_boundary_chore_count` | Let p/q be in lowest terms, with 0 < q ≤ p. Suppose there is a tight comparison cost(source) = cost(target) with a different number of expensive chores. Suppose further that every other bundle u satisfies cost(source) ≤ cost(u). If m = 1 + size(source) + size(target) + Σ size(rest), then 1 + p + (|rest| + 1)·q ≤ m. With n−2 other bundles this is 1 + p + (n−1)q ≤ m. |

The step from "the EFX status changes at r₀ = p/q" to "a tight nonconstant comparison exists" is in `active_boundary/CHAMBERS_REVIEW.md` and is not formalised.

## Three-agent palette helper lemmas (`ResultsEfx/TriValCert/`, namespace `TriValCert`)

These files are copied from `efx2/formal/trivalcert`. The only change is that the import paths were renamed from `TriValCert.*` to `ResultsEfx.TriValCert.*`. **None of them states the main theorem (EFX for m ≤ 11).**

| Lean name | Mathematics |
|---|---|
| `bundle_nonempty` | With strictly positive costs and at least as many chores as agents (m ≥ n), every bundle of an EFX allocation is nonempty (manuscript Lemma 1). |
| `card_two_bundles_le_card_sub_one`, `coeff_l1_le_card_sub_one`, `coeff_l1_le_card_sub_two`, `coeff_l1_le_nine_of_card_eq_eleven` | Each EFX comparison is an integer linear form in the three levels. Its ℓ₁-norm is at most m−1, and at most m−2 under the nonempty-bundle lemma, which gives 9 at m = 11. |
| `isClosed_efxLadders`, `isEFXAt_of_mem_closure`, `exists_isEFXAt_of_mem_closure` | Boundary closure. For a fixed allocation, the set of level vectors at which it is EFX is closed. So if every point of a set T of level vectors has an EFX allocation from a finite menu M, the same holds at every point of the closure of T. |
| `isEFX_relabel`, `exists_isEFX_relabel`, `exists_isEFX_of_sorted_row`, `cost_relabel`, `image_bundle_comp` | Relabelling chores preserves EFX, which justifies the WLOG that one agent's row is sorted. |

## Shared definitions and bridge lemmas (`ResultsEfx/Basic.lean`)

An allocation of m items to n agents is a function `A : Fin m → Fin n`; item g goes to agent `A g`. Valuations and costs are functions `Fin n → Fin m → ℕ`, so agent i values item g at `v i g`.

| Lean name | Mathematics |
|---|---|
| `bundle A j` | X_j = {g : A g = j} |
| `IsEFX0 v A` | Goods EFX₀: for all i ≠ j and every g ∈ X_j, v_i(X_j \ {g}) ≤ v_i(X_i). Sums are `Finset.sum`; `(bundle A j).erase g` is X_j \ {g}. With positive values, EFX₀ is the same as EFX over positively valued goods. |
| `IsEFXChores c A` | Chores EFX: for all i ≠ j and every e ∈ X_i, c_i(X_i \ {e}) ≤ c_i(X_j). |
| `IsAlphaEFXChores c α A` | α-EFX for chores (α ∈ ℚ): c_i(X_i \ {e}) ≤ α · c_i(X_j). |
| `codes n m` | Every list of length m with entries < n, i.e. every owner list (`mem_codes`, `nodup_codes`). |
| `enc A` | The owner list `[A 0, …, A (m−1)]` (`enc_injective`). |
| `efxGoods V n`, `choresBad p q C n`, `choresOK p q C n` | Boolean checkers on owner lists. They are written by structural recursion, so the kernel can evaluate them. |
| `RowsMatch V v` | The list matrix `V` has the rows of `v`. Each instance proves this by `rfl`. |
| `efxGoods_iff` | `efxGoods V n (enc A) = true ↔ IsEFX0 v A`. |
| `choresBad_sound` | `choresBad p q C n (enc A) = true` means some pair (i ≠ j, e ∈ X_i) has residual r > 0 with p·c_i(X_j) ≤ q·r. Then A is not α-EFX for any α < p/q. |
| `choresOK_sound` | `choresOK p q C n (enc A) = true` ⇒ A is (p/q)-EFX. |
| `card_filter_eq_countP` | (#{A : P A}) = (`codes n m`).countP Q whenever P A ↔ Q (enc A). |
| `forall_of_all_codes` | If Q holds on every list in `codes n m`, then it holds on `enc A` for every A. |
| `chunkCount`, `chunkAll`, `chunkCount_succ`, `chunkAll_succ` | Split the enumeration by fixing the first d owners. Each chunk becomes a separate `decide +kernel` theorem, which keeps kernel memory bounded. |

The instance files (`*/Data.lean`, `*/Leaves*.lean`, `*/Main.lean`) are generated by [`gen.py`](gen.py) from the instance matrices. A leaf theorem says that a fixed prefix of owners has exactly N completions that pass the check, or that all completions pass. Each leaf is proved by `decide +kernel`, which is plain kernel evaluation: no `native_decide`, no extra axioms. `Main.lean` adds the leaves back up using `chunkCount_succ`/`chunkAll_succ`, `simp only` and `omega`, and then applies the bridge lemmas.

## Building

You need Lean 4.32.1 and Mathlib at tag v4.32.1. The pinned `lake-manifest.json` is included. In a fresh clone, run `lake exe cache get` and then `lake build`.

The 256 leaf theorems of the 4 × 10 check took about 1 CPU-hour on Apple silicon, at about 3 ms of kernel time per allocation. To regenerate the instance modules, run `python3 gen.py jobs.json`. It computes each prefix's result with NumPy; the Lean kernel then re-proves every one.

Axiom output from the 26 Nov build: `axioms_output_2026-11-26.txt`. Every theorem depends on `[propext, Classical.choice, Quot.sound]` at most, and `chores410_costs` on `[propext]` only.
