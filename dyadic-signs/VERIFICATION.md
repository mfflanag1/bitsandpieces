# Verification record

## Preprint 1 (13 December 2026)

This section records the changes made for the Preprint 1 release and the checks replayed for it. Everything after it is the record of 26 November 2026, left as it was. Hashes quoted there are those of the 26 November files. Current hashes are in `SHA256SUMS`.

### Changes

Manuscript, `paper/dyadic_signs.tex`. The mathematics is unchanged. No definition, statement, proof, table or reference was edited.

1. Abstract. Reordered so that the classification comes first and the single-prime theorem it rests on comes second. One closing sentence was added. It says which statements are checked in Lean, and that the rate with the explicit exponent σ_p is proved in writing only.
2. §1.1. Two sentences were added after "We ask whether these are the only such signs." They say that the results concern this classification only and give no information on the binary Goldbach problem.
3. Acknowledgements. The revised acknowledgement identifies the AI review and the absence of human refereeing. It removes the earlier blanket claim of independent replication. The checks and their limits are described below.
4. The date line now reads "13 December 2026 (Preprint 1)". The PDF carries title and author metadata.

A diff of the two sources shows five changed lines: these four places and the added `\hypersetup` line.

Other files: `README.md` (date line, links, main result, scope, a paragraph on what is formal and what is written, build instructions, disclosure), `paper/build.sh` (new), this section, and `SHA256SUMS` (refreshed, one entry added). Nothing under `lean/` or `checks/` was changed, so `lean/SHA256SUMS` is the 26 November file.

### Checks replayed

Tools: Lean 4.32.1 and Mathlib v4.32.1 at the manifest revision, fetched with `lake exe cache get`; pdfTeX from TeX Live 2026; Python 3.10.14 with mpmath 1.3.0; macOS on arm64. The work was done by Claude Code (Anthropic).

- Both checksum files verified before the edits.
- Lean. `lake build --no-build Mathlib` reported all 8654 targets up to date. `lake build` completed 8725 jobs with exit status 0, no errors, and linter warnings only. `lake env lean Audit.lean` exited 0. Its output is identical to the block under "Full audit output" below: 86 `#print axioms` lines, of which 83 report `[propext, Classical.choice, Quot.sound]`, two report `[propext]` and one reports no axioms.
- Checkers. All nine commands in the table below exited 0. Their outputs equal the files in `checks/outputs/` apart from timing lines. `verify_c5_cert.py` took 12 min 51 s.
- Paper. `sh paper/build.sh` gives 14 pages with no LaTeX warnings, no overfull boxes and no undefined references. Four underfull lines in the bibliography and the hyperref bookmark warnings remain, as before. The 26 November source was also rebuilt, and its text matched the 26 November PDF.
- Written proofs. Sections 2 to 6 were checked step by step by an AI system: transport, the base relations, the induction over primes, the two-split identity, the order and the element of norm four, condition (T_p), parity and trace, the positivity window, seeds, irrationality of ρ, the density of seeds, the sieve, and the proofs of Theorems 1.2 and 1.3 and Corollaries 1.4 and 1.5. No gap was found. Sections 7 and 8 were read and not rederived.

Not done for this release: human review, a new literature search, and a rerun of `c5_rows.py` (see below).

Replayed on 26 November 2026 while this folder was assembled. Nothing was pushed or published. Every check below was run on the files in this folder.

Tools: Lean 4.32.1 (commit `f054605aea4b840552cca2e725580bffd1e1b704`), Mathlib v4.32.1 (manifest rev `520045ab14e26149ee970e2e617ca04b09bde5d6`), pdfTeX 1.40.29 (TeX Live 2026), Python 3.10.14 with mpmath 1.3.0.

## Lean

The build used an already-built local copy of the pinned Mathlib and its eight dependencies, linked as `.lake/packages`. The link and the build output were deleted afterwards, so `lean/` contains no `.lake/`. A fresh user runs `lake exe cache get` instead.

```text
$ lake build --no-build Mathlib
All targets up-to-date (8654 jobs).

$ lake build
Build completed successfully (8725 jobs).
```

Mathlib was not rebuilt. All 62 `GoldbachFormal` modules and 5 `GoldbachReview` modules (plus the two library roots) were compiled from source, with 0 errors. The warnings are linter warnings (unused `simp` arguments and similar).

```text
$ lake env lean Audit.lean      # exit status 0
```

The audit has 86 `#print axioms` lines. 83 report `[propext, Classical.choice, Quot.sound]`. `Certs.allCerts_ok` and `admissible_one` report `[propext]`, and `cover_check` reports no axioms. No declaration depends on `sorryAx` or on any other axiom. The full output is at the end of this file.

Source scan of `lean/`: no `sorry`, `admit`, `native_decide` or `axiom` declarations. Finite checks use `decide` / `decide +kernel`.

### Where the Lean files come from

- The 40 files of the audited prime-cancellation package (39 modules and the PNT notice and licence) are byte-identical to the package and to the project's working Lean tree. The package's own `SHA256SUMS` (46 entries) verified OK.
- `CertSound.lean`, `Certs/`, `Main.lean`, `SeedExamples.lean`, `Qualifying.lean`, `Density.lean` and `DensityDecimal.lean` were added from the same working tree. They carry the finite forcing certificate and the density for Theorem 1.6. In that tree the same declarations were already audited on the standard axioms.
- `GoldbachReview/` is byte-identical to the review modules built and audited on 25 November 2026. `Rate.lean` has SHA-256 `4052cfcd7619c8a171d5221108f6382e9388d9e50f77047f86c31418c83abb5f`, as recorded there.
- `GoldbachFormal.lean` (library root) was extended to import the added modules. `lakefile.toml` declares both libraries. `Audit.lean` merges the package audit, the forcing and seed declarations, and the review audit.

## Paper

The manuscript source was copied from the working draft (SHA-256 `89857161978f2f00d6ff5d4e401bd2122aa002b06fb80f3ba770d78800c42886`). Two edits were made, and the mathematics is unchanged:

1. Section 9, "Formal verification", was replaced with a list matched to the audited Lean declarations above. It covers both libraries and the rate `Review.badRelation_rate`, which is stated as weaker than the σ_p bound of Theorem 1.2. Its labels were checked against the compiled numbering (`thm:main` = Theorem 1.2, `thm:cutoff` = 1.3, `cor:fixed` = 1.4, `cor:growing` = 1.5, `thm:computation` = 1.6). The old section listed Sections 4–6, Theorems 1.2, 1.3, Corollary 1.4 and the density part of Theorem 1.6 as unformalized; that is no longer true for their qualitative forms.
2. In §1.4 (prior work), a short passage was added on pp. 26–29 of Corrádi–Kátai 1969: their Theorems 1–3 and Conjecture 2, none of which concerns centres 2^s or a classification of signs; Theorems 1 and 2 assume C(f) < ∞, which fails for χ₈, χ₋₄ and χ₋₈. This is based on a reading of the full text of the paper during assembly. The text came from a copy the author supplied and is not included in this folder (copyright). Earlier notes had read only pp. 24–25 and the zbMATH review.

There is no AI co-author line in the source. The acknowledgement (an AI-use disclosure, marked as a draft) was left as it was.

```text
$ latexmk -pdf -interaction=nonstopmode dyadic_signs.tex
Output written on dyadic_signs.pdf (14 pages, 409508 bytes).
```

No undefined references or citations. The only warnings are hyperref "Token not allowed in a PDF string" warnings, which affect PDF bookmarks only.

## Checkers

Each was run from `checks/` with `python3 -I -B`. The full outputs are in `checks/outputs/`. All exited with status 0.

| Command | Result | Time |
|---|---|---|
| `merge_check.py` | "total exact two-row certificates built and verified: 215" (11 ≤ p < 200) | 1.6 s |
| `table.py` | Table 1 rows for p < 100 | 1.5 s |
| `test_corn.py` | Cornacchia agrees with brute force for k ≤ 14 ("14 4096 rows recovered 4096") | 0.3 s |
| `small_elim.py 16` | least unforced primes for k ≤ 16: 13, 23, 61, 89, 181, 347, 727, 839, 1663, 3347, 6829, 21929 for k = 5, …, 16 | 0.1 s |
| `examples.py` | the k = 5, 12 and 28 configurations are admissible; transported base rows at k = 4, 5 | 0.03 s |
| `tp_check.py` | "(T_p) characterization verified for all 74 primes 11 <= p < 400" | 0.1 s |
| `starred_seeds.py` | the five starred Table 1 seeds rebuilt as exact two-split certificates | 1.7 s |
| `coverage.py` | Remark 4.6 fractions: covered fraction of k ≤ 10⁶ with prime / all odd seed indices: p = 11: 0.0250 / 0.1772; p = 13: 0.3052 / 0.4815 | 4.6 s |
| `verify_c5_cert.py data/c5_certificate.txt` | "certificate verified for every k in [8, 2050]: 2043 exponents, 21 explicit rows each" | 12 min 51 s |

`c5_rows.py` was not rerun. It needs an order table that is not part of this folder. Its certificate is re-checked independently by `verify_c5_cert.py`.

## Hashes

- `paper/dyadic_signs.pdf`: `df18770aa1e49f0a90a540c6c1fc13a58216f1408235fc609bfeea6743c91eb1`
- `lean/SHA256SUMS`: `ee3f55814096a42a8b48fbb2b0c9893e16e774f02ee72ef6c275a1db8b6075fe`
- `SHA256SUMS` (top level, covers every other file): see the final report; it cannot list its own hash.

## Path and personal-data scan

A recursive `grep -rn` over the whole folder for the local home-directory prefix and for the local user name returns nothing. (The exact patterns are in the staging standard; they are not written here, since this file would then match them.)

No email addresses, cities or phone numbers appear in the shipped files.

## Full audit output

```text
def DyadicSign.PrimeRotation.PrimeCancellation : Prop :=
∀ (α : ℝ), Irrational α → Filter.Tendsto (fun N => primeMean N fun p => phase (α * ↑p)) Filter.atTop (nhds 0)
primeCancellation : PrimeCancellation
@pellSeedShare : ∀ {p : ℕ}, Nat.Prime p → 11 ≤ p → PellSeedShare p
@classification : ∀ {h : ℕ → ℤ}, OddSign h → (¬HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0 ↔ FitsModel h)
'DyadicSign.PrimeRotation.primeCancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.selbergCancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.uniform_selberg_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.primeRotationLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.pellSeedShare' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.primeMean_tendsto_zero_of_mangoldtSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DyadicSign.PrimeRotation.primeMean_tendsto_zero_of_selbergSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DyadicSign.PrimeRotation.primeCancellation_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.primeCancellation_of_selberg' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.exists_dist_rat_of_den_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.selbergCancellation_of_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.selberg_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_Ioc_mul_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.selbergSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.four_mul_abs_sub_round_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_sum_log_sq_phase_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_vonMangoldt_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_lambdaTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.moebiusCoprime_mul_zeta_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_inv_primeFactors_subset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_typeISum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_sieveLam_mul_div_lcm' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.selberg_sieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.card_primes_modEq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.log_le_sieveG' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_vonMangoldt_modEq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.bt_regime' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_vonMangoldt_modEq_le_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_phase_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.sum_norm_sq_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_sq_bilinear_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_block_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.blockCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_block_small_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_block_large_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.norm_typeIISum_le_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.typeI_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.typeII_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.lower_bound_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.pellSeedShare_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeRotation.classification_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.PrimeCounts.one_mod_four_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forced_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forced_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.agrees_with_model_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.agrees_with_model_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Cert.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Certs.allCerts_ok' depends on axioms: [propext]
'DyadicSign.cover_check' does not depend on any axioms
'DyadicSign.reflEven_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.admissible_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.transport_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.uniform_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.admissible_one' depends on axioms: [propext]
'DyadicSign.admissible_chi8' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.chi4_reflOdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.chi8'_reflOdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.reflOdd_iff_reflEven_mul_chi4' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Cert.sound_for' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forced_dvd_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forced_dvd_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forced_dvd_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forced_dvd_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.two_row_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.two_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.seed13_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.seed11_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.classification_of_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.seed13_k63' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.seed11_k979' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.qualifying_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.forcing_and_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.density_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]
@forced_range : ∀ {k : ℕ},
  8 ≤ k → k ≤ 2050 → ∀ {h : ℕ → ℤ}, Admissible k h → ∀ {p : ℕ}, Nat.Prime p → 3 ≤ p → p ≤ 83 → h p = h 3 ^ bexp p
forcing_and_density : (∀ {k : ℕ},
    QualifyingExponent k →
      ∀ {h : ℕ → ℤ}, Admissible k h → ∀ {p : ℕ}, Nat.Prime p → 3 ≤ p → p ≤ 83 → h p = h 3 ^ bexp p) ∧
  HasNaturalDensity QualifyingExponent (1 - 137 / 60 * ∏ p ∈ Nat.primesLE 2048, (1 - (↑p)⁻¹))
def DyadicSign.PellConstruction.PrimeIntervalDistribution : Prop :=
∀ (θ β a b : ℝ),
  Irrational θ →
    0 ≤ a →
      a < b →
        b ≤ 1 →
          Filter.Tendsto
            (fun N =>
              ↑(Nat.count (fun ℓ => Nat.Prime ℓ ∧ ℓ % 4 = 1 ∧ a ≤ Int.fract (θ * ↑ℓ + β) ∧ Int.fract (θ * ↑ℓ + β) < b)
                    N) /
                ↑(Nat.count Nat.Prime N))
            Filter.atTop (nhds ((b - a) / 2))
DyadicSign.Review.primeIntervalDistribution : DyadicSign.PellConstruction.PrimeIntervalDistribution
@DyadicSign.Review.richSeeds : ∀ {p : ℕ}, Nat.Prime p → 11 ≤ p → DyadicSign.RichSeeds p
def DyadicSign.RichSeeds : ℕ → Prop :=
fun p => ∀ (B : ℝ), ∃ S, (∀ ℓ ∈ S, DyadicSign.PrimeSeed p ℓ) ∧ B ≤ ∑ ℓ ∈ S, (↑ℓ)⁻¹
@DyadicSign.Review.badRelation_density_zero : ∀ {p : ℕ},
  Nat.Prime p → 11 ≤ p → DyadicSign.HasNaturalDensity (DyadicSign.BadRelation p) 0
DyadicSign.Review.badCutoff_density_zero : ∀ (P : ℕ), DyadicSign.HasNaturalDensity (DyadicSign.BadCutoff P) 0
def DyadicSign.BadCutoff : ℕ → ℕ → Prop :=
fun P k => 3 ≤ k ∧ ∃ h, DyadicSign.Admissible k h ∧ ∃ n ≤ P, Odd n ∧ h n ≠ DyadicSign.signModel h n
@DyadicSign.Review.hostile_classification : ∀ {g : ℕ → ℤ},
  DyadicSign.OddSign g → (¬DyadicSign.HasNaturalDensity (DyadicSign.HostileAt g) 0 ↔ DyadicSign.HostileModel g)
DyadicSign.Review.not_density_zero_iff_limsup_pos : ∀ (P : ℕ → Prop),
  ¬DyadicSign.HasNaturalDensity P 0 ↔ 0 < Filter.limsup (fun N => ↑(Nat.count P N) / ↑N) Filter.atTop
DyadicSign.Review.fitsModel_iff : ∀ (h : ℕ → ℤ),
  DyadicSign.FitsModel h ↔ (∀ (n : ℕ), Odd n → h n = 1) ∨ ∀ (n : ℕ), Odd n → h n = DyadicSign.chi8 n
@DyadicSign.Review.classification_unfolded : ∀ {h : ℕ → ℤ},
  DyadicSign.OddSign h →
    (0 <
        Filter.limsup
          (fun N => ↑(Nat.count (fun k => 3 ≤ k ∧ ∀ (v : ℕ), Odd v → v < 2 ^ k → h v = h (2 ^ k - v)) N) / ↑N)
          Filter.atTop ↔
      (∀ (n : ℕ), Odd n → h n = 1) ∨ ∀ (n : ℕ), Odd n → h n = DyadicSign.chi8 n)
@DyadicSign.Review.recip_lower : ∀ {S : ℕ → Prop},
  (∀ (ℓ : ℕ), S ℓ → Nat.Prime ℓ) →
    ∀ {c : ℝ},
      0 ≤ c →
        ∀ {N₀ : ℕ},
          (∀ N ≥ N₀, c * ↑(Nat.count Nat.Prime N) ≤ ↑(Nat.count S N)) →
            ∀ (X : ℕ),
              c * ∑ p ∈ Finset.Ioc 0 X with Nat.Prime p, (↑p)⁻¹ ≤ ∑ p ∈ Finset.Ioc 0 X with S p, (↑p)⁻¹ + c * ↑N₀
'DyadicSign.Review.primeIntervalDistribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.richSeeds' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.badRelation_density_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.badCutoff_density_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.hostile_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.not_density_zero_iff_limsup_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.fitsModel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.classification_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.recip_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.sum_prime_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
@DyadicSign.Review.free_count_le : ∀ {S : ℕ → Prop},
  (∀ (ℓ : ℕ), S ℓ → Nat.Prime ℓ) →
    ∀ {c : ℝ},
      0 ≤ c →
        c ≤ 1 →
          ∀ {N₀ : ℕ},
            (∀ N ≥ N₀, c * ↑(Nat.count Nat.Prime N) ≤ ↑(Nat.count S N)) →
              ∃ C,
                0 ≤ C ∧ ∀ (X : ℕ), 3 ≤ X → ∑ n ∈ Finset.Ioc 0 X, DyadicSign.Review.ind S n ≤ C * ↑X * Real.log ↑X ^ (-c)
@DyadicSign.Review.badRelation_rate : ∀ {p : ℕ},
  Nat.Prime p →
    11 ≤ p →
      ∃ c, 0 < c ∧ ∃ C, ∀ (K : ℕ), 3 ≤ K → ↑(Nat.count (DyadicSign.BadRelation p) K) ≤ C * ↑K * Real.log ↑K ^ (-c)
def DyadicSign.BadRelation : ℕ → ℕ → Prop :=
fun p k => 3 ≤ k ∧ ∃ h, DyadicSign.Admissible k h ∧ h p ≠ h (p - 8)
'DyadicSign.Review.free_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DyadicSign.Review.badRelation_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Bibliography check (26 Nov)

All 12 entries checked. Sources: arXiv API and abstract pages, Crossref (`api.crossref.org`), zbMATH Open API, publisher tables of contents, author-hosted PDFs. Recompiled with `latexmk -pdf -interaction=nonstopmode` (no errors, no undefined references or citations); auxiliary files removed; `SHA256SUMS` regenerated and checked with `shasum -a 256 -c`.

Corrections:
- Mangerel 2024: page range `11865ff.` replaced by `11865--11877`; DOI 10.1093/imrn/rnae149 added (Crossref).
- Mangerel 2025: now published, *Mathematika* 72 (2026), no. 1, e70061, doi:10.1112/mtk.70061 (Crossref; online 23 Nov 2025).
- Spiro 1992: title is "Additive uniqueness sets **for** arithmetic functions" (publisher metadata via Crossref; zbMATH lists "of").
- Vinogradov: publisher place "Interscience, New York, 1954" (zbMATH 0055.27504); Dover reprint place added.

Confirmed unchanged: Corrádi–Kátai, Davenport, De Koninck–Kátai, de Weger (zbMATH 1308.11041), De Koninck–Germán–Kátai, Elliott, Krishnamoorthy (arXiv), Vaughan 1977. In-text locators `[Davenport, Ch. 25]` ("An exponential sum formed with primes") and `[Davenport, Chs. 20, 22]` (prime number theorem for arithmetic progressions I, II) match the chapter titles in Springer's chapter metadata.

Unverified fields: none.

PDF `paper/dyadic_signs.pdf` SHA-256: `21681cf8d6f1e72d4e120c7bbd7643f7acfe87c20f09cc8f57fafbd6f6adffd3`.
