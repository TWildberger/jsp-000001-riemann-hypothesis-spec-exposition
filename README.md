# `JSP-000001` (`MathDB #315854` — Riemann Hypothesis): Machine-Checked Lean 4.36.0 Specification Audit & Implication-Lattice Companion

Standalone, zero-`sorry`, zero-`native_decide` **Lean `v4.36.0`** (`leanprover/lean4:v4.36.0`, stock Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Palomar `v0.4`) specification-audit and implication-lattice companion package for **`JSP-000001`** (`MathDB #315854` — *Riemann hypothesis*, Riemann 1859).

This package accompanies the `+20%` **MathDB Public Exposition** submission for `MathDB #315854` (`Exposition` category only — zero solver discovery claim; full credit for the November 20, 2026 machine-checked Lean 4 proof of `RiemannHypothesis` belongs to Levent Alpöge, certified November 21, 2026 by the Lean FRO and Mathlib communities).

---

## 1. Main Machine-Checked Flagship Theorems (`Solution.lean`)

All public definitions (`IsNontrivialZetaZero`, `NaiveUnguardedRH`, `NaiveNoTrivialZeroGuardRH`, `NaiveNoPoleGuardFor`, `GuardedRHFor`, `ZeroFreeHalfPlane`, `AbstractSymmetricZeroSet`, `AbstractZeroFreeHalfPlane`, `PsiPrimeErrorBound`, `ThetaPrimeErrorBound`) and theorem signatures match `Challenge.lean` byte-for-byte and operate directly on Mathlib's `RiemannHypothesis`, `riemannZeta`, `completedRiemannZeta`, `completedRiemannZeta₀`, `Chebyshev.psi`, and `Chebyshev.theta`:

| Theorem in `Solution.lean` | Mathematical & Specification Result Audited | Status & Axiom Footprint |
| :--- | :--- | :--- |
| `RiemannHypothesisSpecExposition.t1_mathlib_riemannHypothesis_guard_audit` | **Exact Mathlib `RiemannHypothesis` Guard Audit & Degenerate-Variant Falsification:** Proves every `s = -2(n + 1)` (`n : ℕ`) satisfies `riemannZeta s = 0`, `s.re ≠ 1/2`, and `s ≠ 1`, refuting `NaiveUnguardedRH` and `NaiveNoTrivialZeroGuardRH`; establishes the simple-pole residue `(s - 1)ζ(s) → 1` alongside Mathlib's totalized `riemannZeta 1 ≠ 0`; proves `GuardedRHFor ζ_alt ↔ RiemannHypothesis` for every `{1}ᶜ`-preserving totalization `ζ_alt`; and refutes `NaiveNoPoleGuardFor (Function.update riemannZeta 1 0)`. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `RiemannHypothesisSpecExposition.t2_half_plane_nonvanishing_and_critical_strip_localization` | **Half-Plane Non-Vanishing & Critical-Strip Localization:** Proves `riemannZeta s ≠ 0` for `1 ≤ s.re`, exact trivial-zero equivalence on `s.re ≤ 0`, unconditional equivalence `IsNontrivialZetaZero ρ ↔ (riemannZeta ρ = 0 ∧ 0 < ρ.re < 1)`, and under `RiemannHypothesis` exact critical-line localization `ρ.re = 1/2` plus non-vanishing across `1/2 < s.re` and `0 < s.re < 1/2`. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `RiemannHypothesisSpecExposition.t3_functional_equation_and_conjugation_zero_symmetries` | **Functional-Equation & Conjugation Zero Symmetries:** Proves `ζ(conj s) = conj(ζ(s))`, `Λ(1 - s) = Λ(s)`, `Λ₀(1 - s) = Λ₀(s)`, lifts `s ↔ 1 - s` and `s ↔ 1 - conj s` via `Complex.Gammaℝ_ne_zero_of_re_pos` to `IsNontrivialZetaZero` directly on `riemannZeta`, and characterizes `s.re = 1/2` as the unique fixed axis of `s ↦ 1 - conj s`. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `RiemannHypothesisSpecExposition.t4_quasi_riemann_zero_free_half_plane_lattice` | **Quasi-Riemann `θ ∈ [1/2, 1)` Implication Lattice (`JSP-000001` vs. `JSP-001050`):** Proves `RiemannHypothesis ↔ ZeroFreeHalfPlane (1/2)` (using `s ↔ 1 - s` symmetry for the reverse arrow), symmetric strip confinement `1 - θ ≤ ρ.re ≤ θ`, lower bound `1/2 ≤ θ` whenever a nontrivial zero exists, monotonicity `θ₁ ≤ θ₂ → ZeroFreeHalfPlane θ₁ → ZeroFreeHalfPlane θ₂`, unconditional `ZeroFreeHalfPlane 1`, and strict logical separation for every `θ ∈ (1/2, 1)` via explicit 4-point strip-symmetric zero sets `Z_θ`. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `RiemannHypothesisSpecExposition.t5_prime_error_exponent_transfer_and_sqrt_barrier` | **Prime-Error Exponent Transfer & `θ = 1/2` Square-Root Barrier:** Proves `1/2 ≤ max θ (1 - θ)` with unique minimum at `θ = 1/2`, monotone `Asymptotics.IsBigO` transfer yielding `|ψ(x) - x| = O(x^(1/2 + ε))` at `θ = 1/2`, `(ψ - ϑ) =O[atTop] √·` and `PsiPrimeErrorBound θ ↔ ThetaPrimeErrorBound θ` for all `θ ≥ 1/2`, and a Costa–Pereira lower-bound obstruction proving `(ψ - ϑ) ≠ O(x^α)` for every `α < 1/2`. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |
| `RiemannHypothesisSpecExposition.t6_compact_zero_finiteness_and_dirichlet_euler_anchor` | **Compact Zero Finiteness, Dirichlet–Euler Bridge & PNT Baseline:** Proves `(S ∩ {ρ | IsNontrivialZetaZero ρ}).Finite` for every compact `S : Set ℂ`, Dirichlet-series and prime Euler-product equality on `1 < s.re`, and `Chebyshev.psi ~[atTop] id` and `Chebyshev.theta ~[atTop] id`. | **Proved** (`0` `sorry`, `[propext, Classical.choice, Quot.sound]`) |

---

## 2. Package Layout & Verification

- `Challenge.lean`: Frozen specification defining the audit predicates and six target theorems (`t1`–`t6`).
- `Solution.lean`: Complete `0`-`sorry`, `0`-`native_decide` proofs over stock Mathlib `v4.36.0`.
- `Audit.lean`: Compile-time metaprogram verifying `Lean.collectAxioms` (`⊆ [propext, Classical.choice, Quot.sound]`) and verbatim definition-block equality between `Challenge.lean` and `Solution.lean`.
- `comparator.json`: Palomar `v0.4` comparator configuration for 6-kernel `--paranoid` verification (`lean`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `comparator`).

```bash
lake build Challenge Solution Audit
```
