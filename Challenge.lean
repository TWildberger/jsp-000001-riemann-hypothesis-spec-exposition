/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# `JSP-000001` (`MathDB #315854` — Riemann Hypothesis): Specification Audit & Implication-Lattice Companion (`Challenge.lean`)

Frozen Palomar `v0.4` challenge specification directly over stock Mathlib (`leanprover/lean4:v4.36.0`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) auditing `RiemannHypothesis`, `riemannZeta`,
`completedRiemannZeta`, `completedRiemannZeta₀`, `Chebyshev.psi`, and `Chebyshev.theta`:

1. **`t1_mathlib_riemannHypothesis_guard_audit`:** Non-vacuity of both guards in Mathlib's
   `RiemannHypothesis` (`¬∃ n : ℕ, s = -2 * (n + 1)` and `s ≠ 1`), refutation of naive unguarded
   variants on `riemannZeta`, pole residue `1` vs. totalized value `riemannZeta 1 ≠ 0`, and
   invariance under pole reassignment (`Function.update riemannZeta 1 0` falsifies dropping `s ≠ 1`).
2. **`t2_half_plane_nonvanishing_and_critical_strip_localization`:** Non-vanishing on `1 ≤ s.re`,
   exact trivial-zero classification on `s.re ≤ 0`, unconditional equivalence between Mathlib's
   nontrivial-zero guards and open critical-strip membership `0 < ρ.re < 1`, and under
   `RiemannHypothesis` exact critical-line localization `ρ.re = 1 / 2` plus half-plane/half-strip
   non-vanishing across `1 / 2 < s.re` and `0 < s.re < 1 / 2`.
3. **`t3_functional_equation_and_conjugation_zero_symmetries`:** Conjugation symmetry
   `ζ(conj s) = conj(ζ(s))`, completed zeta functional equation `Λ(1 - s) = Λ(s)` and
   `Λ₀(1 - s) = Λ₀(s)`, lifted reflection symmetry `IsNontrivialZetaZero (1 - s) ↔ IsNontrivialZetaZero s`
   and `IsNontrivialZetaZero (1 - conj s) ↔ IsNontrivialZetaZero s` directly on `riemannZeta`, and
   `s.re = 1 / 2` as the unique fixed axis of `s ↦ 1 - conj s`.
4. **`t4_quasi_riemann_zero_free_half_plane_lattice`:** Formalizes `ZeroFreeHalfPlane θ`
   (`JSP-001050` quasi-Riemann regime vs. `JSP-000001` full `RiemannHypothesis`), proves
   `RiemannHypothesis ↔ ZeroFreeHalfPlane (1 / 2)` via `s ↔ 1 - s` symmetry, symmetric strip
   confinement `1 - θ ≤ ρ.re ≤ θ`, lower bound `1 / 2 ≤ θ` whenever a nontrivial zero exists,
   monotonicity `θ₁ ≤ θ₂ → ZeroFreeHalfPlane θ₁ → ZeroFreeHalfPlane θ₂`, and strict logical
   separation for every `θ ∈ (1 / 2, 1)` on strip-symmetric zero predicates.
5. **`t5_prime_error_exponent_transfer_and_sqrt_barrier`:** Unique minimization of `max θ (1 - θ)`
   at `θ = 1 / 2`, monotone `Asymptotics.IsBigO` exponent transfer for `|ψ(x) - x| = O(x^(θ + ε))`,
   equivalence between `ψ` and `θ` prime-error exponents across all `θ ≥ 1 / 2`, and an unconditional
   Costa–Pereira prime-power barrier proving `(ψ - θ) ≠ O(x^α)` for every `α < 1 / 2`.
6. **`t6_compact_zero_finiteness_and_dirichlet_euler_anchor`:** Compactness-based finiteness of
   nontrivial zeros in every bounded critical-strip box, Dirichlet-series and Euler-product
   identities on `1 < s.re`, and the unconditional Prime Number Theorem baseline `ψ(x) ~ x` and
   `ϑ(x) ~ x`.
-/

@[expose] public section

namespace RiemannHypothesisSpecExposition

open Filter Asymptotics
open scoped Topology ComplexConjugate

/-- A complex number `s` is a nontrivial zero of `riemannZeta` when `riemannZeta s = 0` and both
syntactic guards in Mathlib's `RiemannHypothesis` hold (`s` is neither a negative even integer
`-2 * (n + 1)` nor the pole point `1`). -/
def IsNontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

/-- Naive unguarded variant omitting both the trivial-zero guard and the `s ≠ 1` pole guard. -/
def NaiveUnguardedRH : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → s.re = 1 / 2

/-- Partially guarded variant keeping `s ≠ 1` while omitting the negative-even-integer guard. -/
def NaiveNoTrivialZeroGuardRH : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → s.re = 1 / 2

/-- Partially guarded variant over an arbitrary totalization `ζ_alt` of `ζ(s)` at `s = 1` that
keeps the trivial-zero guard while omitting `s ≠ 1`. -/
def NaiveNoPoleGuardFor (ζ_alt : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, ζ_alt s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s.re = 1 / 2

/-- Guarded `RiemannHypothesis` predicate evaluated on an arbitrary totalization `ζ_alt : ℂ → ℂ`. -/
def GuardedRHFor (ζ_alt : ℂ → ℂ) : Prop :=
  ∀ (s : ℂ) (_ : ζ_alt s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2

/-- Quasi-Riemann zero-free half-plane predicate (`JSP-001050` vs. `JSP-000001`): all nontrivial
zeros of `riemannZeta` satisfy `Re(s) ≤ θ`, equivalently `riemannZeta` has no zeros in the open
half-plane `Re(s) > θ` (with `s ≠ 1`). -/
def ZeroFreeHalfPlane (θ : ℝ) : Prop :=
  ∀ s : ℂ, IsNontrivialZetaZero s → s.re ≤ θ

/-- Abstract strip-symmetric zero set capturing the critical-strip localization (`0 < Re(s) < 1`),
functional-equation reflection (`s ↦ 1 - s`), and conjugation symmetry (`s ↦ conj s`) of
L-function nontrivial zeros without committing to `θ = 1 / 2`. -/
def AbstractSymmetricZeroSet (Z : Set ℂ) : Prop :=
  (∀ s ∈ Z, 0 < s.re ∧ s.re < 1) ∧
  (∀ s ∈ Z, 1 - s ∈ Z) ∧
  (∀ s ∈ Z, conj s ∈ Z)

/-- Quasi-Riemann half-plane bound `Re(s) ≤ θ` evaluated on an abstract zero set `Z : Set ℂ`. -/
def AbstractZeroFreeHalfPlane (Z : Set ℂ) (θ : ℝ) : Prop :=
  ∀ s ∈ Z, s.re ≤ θ

/-- Asymptotic prime-distribution error bound `ψ(x) - x = O(x^(α + ε))` as `x → ∞` for every
`ε > 0`, expressed over Mathlib's second Chebyshev function `Chebyshev.psi`. -/
def PsiPrimeErrorBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] (fun x : ℝ ↦ x ^ (α + ε))

/-- Asymptotic prime-distribution error bound `ϑ(x) - x = O(x^(α + ε))` as `x → ∞` for every
`ε > 0`, expressed over Mathlib's first Chebyshev function `Chebyshev.theta`. -/
def ThetaPrimeErrorBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] (fun x : ℝ ↦ x ^ (α + ε))

/-- **Flagship Theorem 1 (`t1` — Exact Mathlib `RiemannHypothesis` Guard Audit & Degenerate-Variant
Falsification):**
1. Mathlib's `RiemannHypothesis` unfolds identically to `∀ s, IsNontrivialZetaZero s → s.re = 1 / 2`.
2. Every negative even integer `s = -2 * (n + 1)` (`n : ℕ`) is an actual zero of `riemannZeta`
   with `s.re ≠ 1 / 2` and `s ≠ 1`, unconditionally refuting both `NaiveUnguardedRH` and
   `NaiveNoTrivialZeroGuardRH`.
3. At `s = 1`, `(s - 1) * riemannZeta s → 1` along `𝓝[≠] 1` (simple pole of residue `1`), while
   Mathlib's totalized Hurwitz-even convention assigns a nonzero finite value `riemannZeta 1 ≠ 0`.
4. Keeping the explicit `s ≠ 1` guard makes `GuardedRHFor ζ_alt` invariant across *every*
   reassignment `ζ_alt` agreeing with `riemannZeta` on `{1}ᶜ`, whereas omitting `s ≠ 1`
   (`NaiveNoPoleGuardFor`) is unconditionally false under zero-default pole totalization
   `Function.update riemannZeta 1 0`. -/
theorem t1_mathlib_riemannHypothesis_guard_audit :
    (RiemannHypothesis ↔ ∀ s : ℂ, IsNontrivialZetaZero s → s.re = 1 / 2) ∧
    (∀ n : ℕ,
      riemannZeta (-2 * (n + 1)) = 0 ∧
      (-2 * (n + 1 : ℂ)).re ≠ 1 / 2 ∧
      (-2 * (n + 1 : ℂ)) ≠ 1) ∧
    ¬NaiveUnguardedRH ∧
    ¬NaiveNoTrivialZeroGuardRH ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) ∧
    riemannZeta 1 ≠ 0 ∧
    (∀ ζ_alt : ℂ → ℂ, (∀ s : ℂ, s ≠ 1 → ζ_alt s = riemannZeta s) →
      (GuardedRHFor ζ_alt ↔ RiemannHypothesis)) ∧
    ¬NaiveNoPoleGuardFor (Function.update riemannZeta 1 0) := by
  sorry

/-- **Flagship Theorem 2 (`t2` — Half-Plane Non-Vanishing & Critical-Strip Localization):**
1. `riemannZeta s ≠ 0` on the entire closed right half-plane `1 ≤ s.re` (covering both the
   Euler-product half-plane `1 < s.re` and the Prime Number Theorem boundary `s.re = 1`).
2. On the closed left half-plane `s.re ≤ 0`, `riemannZeta s = 0` holds if and only if
   `∃ n : ℕ, s = -2 * (n + 1)`.
3. Consequently, `IsNontrivialZetaZero ρ` is *unconditionally equivalent* to `riemannZeta ρ = 0`
   inside the open critical strip `0 < ρ.re < 1`.
4. Under `RiemannHypothesis`, every nontrivial zero satisfies `0 < ρ.re ∧ ρ.re < 1 ∧ ρ.re = 1 / 2`,
   and `riemannZeta s ≠ 0` holds across both `1 / 2 < s.re` (including `s ≠ 1` and `s = 1`) and
   the left half-strip `0 < s.re < 1 / 2`. -/
theorem t2_half_plane_nonvanishing_and_critical_strip_localization :
    (∀ s : ℂ, 1 ≤ s.re → riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, s.re ≤ 0 → (riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1))) ∧
    (∀ ρ : ℂ, IsNontrivialZetaZero ρ ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧
    (RiemannHypothesis →
      (∀ ρ : ℂ, IsNontrivialZetaZero ρ → 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.re = 1 / 2) ∧
      (∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → riemannZeta s ≠ 0)) := by
  sorry

/-- **Flagship Theorem 3 (`t3` — Functional-Equation & Complex-Conjugation Zero Symmetries in the
Critical Strip):**
1. Conjugation symmetry `riemannZeta (conj s) = conj (riemannZeta s)` preserves real parts,
   zerohood, and `IsNontrivialZetaZero`.
2. Both `completedRiemannZeta` (`Λ`) and entire `completedRiemannZeta₀` (`Λ₀`) are invariant under
   `s ↦ 1 - s`, and `completedRiemannZeta (conj s) = conj (completedRiemannZeta s)`.
3. Via the non-vanishing Archimedean factor `Complex.Gammaℝ` on `0 < s.re`, the reflection
   `s ↦ 1 - s` and critical-line reflection `s ↦ 1 - conj s` preserve `IsNontrivialZetaZero`
   directly on `riemannZeta`.
4. The critical line `s.re = 1 / 2` is the unique fixed axis of the involution `s ↦ 1 - conj s`. -/
theorem t3_functional_equation_and_conjugation_zero_symmetries :
    (∀ s : ℂ,
      riemannZeta (conj s) = conj (riemannZeta s) ∧
      (conj s).re = s.re ∧
      (riemannZeta (conj s) = 0 ↔ riemannZeta s = 0) ∧
      (IsNontrivialZetaZero (conj s) ↔ IsNontrivialZetaZero s)) ∧
    (∀ s : ℂ,
      completedRiemannZeta (1 - s) = completedRiemannZeta s ∧
      completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s ∧
      completedRiemannZeta (conj s) = conj (completedRiemannZeta s)) ∧
    (∀ s : ℂ,
      (IsNontrivialZetaZero (1 - s) ↔ IsNontrivialZetaZero s) ∧
      (IsNontrivialZetaZero (1 - conj s) ↔ IsNontrivialZetaZero s)) ∧
    (∀ s : ℂ, 1 - conj s = s ↔ s.re = 1 / 2) := by
  sorry

/-- **Flagship Theorem 4 (`t4` — Quasi-Riemann Zero-Free Half-Plane `θ ∈ [1/2, 1)` Implication
Lattice: `JSP-000001` vs. `JSP-001050`):**
1. `RiemannHypothesis` is logically equivalent to the optimal half-plane bound
   `ZeroFreeHalfPlane (1 / 2)` (using `s ↔ 1 - s` zero symmetry for the reverse implication).
2. Any quasi-Riemann bound `ZeroFreeHalfPlane θ` confines all nontrivial zeros symmetrically to
   `1 - θ ≤ ρ.re ≤ θ`, and forces `1 / 2 ≤ θ` whenever at least one nontrivial zero exists.
3. `ZeroFreeHalfPlane` is monotone (`θ₁ ≤ θ₂ → ZeroFreeHalfPlane θ₁ → ZeroFreeHalfPlane θ₂`) and
   holds unconditionally at `θ = 1`.
4. Strict scope separation (`JSP-001050` vs. `JSP-000001`): for every `θ ∈ (1 / 2, 1)`, there
   exists an explicit finite strip-symmetric zero set `Z_θ` satisfying `AbstractSymmetricZeroSet Z_θ`
   and `AbstractZeroFreeHalfPlane Z_θ θ`, yet refuting `AbstractZeroFreeHalfPlane Z_θ θ'` for every
   `θ' < θ` (and in particular refuting `AbstractZeroFreeHalfPlane Z_θ (1 / 2)`). -/
theorem t4_quasi_riemann_zero_free_half_plane_lattice :
    (RiemannHypothesis ↔ ZeroFreeHalfPlane (1 / 2)) ∧
    (∀ θ : ℝ, ZeroFreeHalfPlane θ →
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ → 1 - θ ≤ ρ.re ∧ ρ.re ≤ θ) ∧
    (∀ θ : ℝ, (∃ ρ : ℂ, IsNontrivialZetaZero ρ) → ZeroFreeHalfPlane θ → 1 / 2 ≤ θ) ∧
    (∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ → ZeroFreeHalfPlane θ₁ → ZeroFreeHalfPlane θ₂) ∧
    ZeroFreeHalfPlane 1 ∧
    (∀ θ : ℝ, 1 / 2 < θ → θ < 1 →
      ∃ Z : Set ℂ,
        Z.Finite ∧
        AbstractSymmetricZeroSet Z ∧
        AbstractZeroFreeHalfPlane Z θ ∧
        (∀ θ' : ℝ, θ' < θ → ¬AbstractZeroFreeHalfPlane Z θ') ∧
        ¬AbstractZeroFreeHalfPlane Z (1 / 2)) := by
  sorry

/-- **Flagship Theorem 5 (`t5` — Prime-Error Exponent Transfer Schema `θ ↦ O(x^(θ + ε))` & Optimal
`θ = 1 / 2` Square-Root Barrier):**
1. The symmetric functional-equation exponent envelope `max θ (1 - θ)` satisfies
   `1 / 2 ≤ max θ (1 - θ)` for all `θ : ℝ`, with equality `max θ (1 - θ) = 1 / 2 ↔ θ = 1 / 2`.
2. `PsiPrimeErrorBound` transfers monotonically (`α₁ ≤ α₂ → PsiPrimeErrorBound α₁ → PsiPrimeErrorBound α₂`),
   so any symmetric explicit-formula bound `PsiPrimeErrorBound (max θ (1 - θ))` achieves
   `PsiPrimeErrorBound (1 / 2)` (`|ψ(x) - x| = O(x^(1 / 2 + ε))` for all `ε > 0`) at `θ = 1 / 2`.
3. Higher prime powers satisfy `(ψ - ϑ) =O[atTop] √·` and `(ψ - ϑ) =O[atTop] (x^(1 / 2 + ε))` for
   all `ε > 0`, making `PsiPrimeErrorBound θ` and `ThetaPrimeErrorBound θ` equivalent across every
   `θ ≥ 1 / 2`.
4. Conversely, by Costa–Pereira and Chebyshev's lower bound, `(ψ - ϑ)` is *never* `O(x^α)` for any
   `α < 1 / 2`, so `PsiPrimeErrorBound α` and `ThetaPrimeErrorBound α` cannot simultaneously hold
   below the `1 / 2` square-root barrier. -/
theorem t5_prime_error_exponent_transfer_and_sqrt_barrier :
    (∀ θ : ℝ, 1 / 2 ≤ max θ (1 - θ) ∧ (max θ (1 - θ) = 1 / 2 ↔ θ = 1 / 2)) ∧
    (∀ α₁ α₂ : ℝ, α₁ ≤ α₂ → PsiPrimeErrorBound α₁ → PsiPrimeErrorBound α₂) ∧
    (∀ θ : ℝ, θ = 1 / 2 → PsiPrimeErrorBound (max θ (1 - θ)) → PsiPrimeErrorBound (1 / 2)) ∧
    ((fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop] Real.sqrt) ∧
    (∀ θ : ℝ, 1 / 2 ≤ θ → (PsiPrimeErrorBound θ ↔ ThetaPrimeErrorBound θ)) ∧
    (∀ α : ℝ, α < 1 / 2 →
      ¬((fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop] (fun x : ℝ ↦ x ^ α)) ∧
      ¬(PsiPrimeErrorBound α ∧ ThetaPrimeErrorBound α)) := by
  sorry

/-- **Flagship Theorem 6 (`t6` — Compact Zero Finiteness, Dirichlet–Euler Bridge, and Unconditional
PNT Anchor):**
1. Every compact subset `S : Set ℂ` (in particular every truncated critical-strip rectangle
   `[0, 1] × [-T, T]`) contains only finitely many nontrivial zeros of `riemannZeta`.
2. For every `s : ℂ` with `1 < s.re`, `riemannZeta s` equals both the convergent Dirichlet series
   `∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s` and the convergent Euler product over primes
   `∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹`.
3. Unconditionally (from the `Re(s) ≥ 1` zero-free boundary in `t2`), Chebyshev's prime-counting
   functions satisfy `Chebyshev.psi ~[atTop] id` and `Chebyshev.theta ~[atTop] id`. -/
theorem t6_compact_zero_finiteness_and_dirichlet_euler_anchor :
    (∀ S : Set ℂ, IsCompact S → (S ∩ {ρ : ℂ | IsNontrivialZetaZero ρ}).Finite) ∧
    (∀ s : ℂ, 1 < s.re →
      riemannZeta s = (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s) ∧
      (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹) = riemannZeta s) ∧
    (Chebyshev.psi ~[atTop] id) ∧
    (Chebyshev.theta ~[atTop] id) := by
  sorry

end RiemannHypothesisSpecExposition
