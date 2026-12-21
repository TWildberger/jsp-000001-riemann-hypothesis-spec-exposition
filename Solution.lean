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
# `JSP-000001` (`MathDB #315854` — Riemann Hypothesis): Specification Audit & Implication-Lattice Companion (`Solution.lean`)

Discharges all six flagship theorems (`t1_mathlib_riemannHypothesis_guard_audit` through
`t6_compact_zero_finiteness_and_dirichlet_euler_anchor`) unconditionally in Lean `v4.36.0` over
stock Mathlib (`0` `sorry`, `0` `admit`, `0` `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]`).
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

private lemma neg_two_mul_nat_add_one_re (n : ℕ) :
    (-2 * (n + 1 : ℂ)).re = -2 * ((n : ℝ) + 1) := by
  simp

private lemma neg_two_mul_nat_add_one_ne_one (n : ℕ) :
    (-2 * (n + 1 : ℂ)) ≠ 1 := by
  intro h
  have hre : (-2 * (n + 1 : ℂ)).re = (1 : ℂ).re := congrArg Complex.re h
  rw [neg_two_mul_nat_add_one_re, Complex.one_re] at hre
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma nontrivial_zero_iff_critical_strip (ρ : ℂ) :
    IsNontrivialZetaZero ρ ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · rintro ⟨hζ, htriv, _⟩
    have hpos : 0 < ρ.re := by
      by_contra! hle
      exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hζ)
    have hlt1 : ρ.re < 1 := by
      by_contra! hge
      exact riemannZeta_ne_zero_of_one_le_re hge hζ
    exact ⟨hζ, hpos, hlt1⟩
  · rintro ⟨hζ, hpos, hlt1⟩
    refine ⟨hζ, ?_, ?_⟩
    · rintro ⟨n, rfl⟩
      rw [neg_two_mul_nat_add_one_re] at hpos
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · rintro rfl
      simp at hlt1

private lemma riemannZeta_eq_zero_iff_completed_of_strip {s : ℂ}
    (h0 : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h0
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  tauto

private lemma isNontrivialZetaZero_conj_iff (s : ℂ) :
    IsNontrivialZetaZero (conj s) ↔ IsNontrivialZetaZero s := by
  rw [nontrivial_zero_iff_critical_strip, nontrivial_zero_iff_critical_strip,
    riemannZeta_conj, map_eq_zero, Complex.conj_re]

private lemma isNontrivialZetaZero_one_sub_iff (s : ℂ) :
    IsNontrivialZetaZero (1 - s) ↔ IsNontrivialZetaZero s := by
  rw [nontrivial_zero_iff_critical_strip, nontrivial_zero_iff_critical_strip]
  constructor
  · rintro ⟨hζ, h0, h1⟩
    have hs0 : 0 < s.re := by simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    have hs1 : s.re < 1 := by simp only [Complex.sub_re, Complex.one_re] at h0; linarith
    have hΛ : completedRiemannZeta (1 - s) = 0 :=
      (riemannZeta_eq_zero_iff_completed_of_strip h0).mp hζ
    rw [completedRiemannZeta_one_sub] at hΛ
    exact ⟨(riemannZeta_eq_zero_iff_completed_of_strip hs0).mpr hΛ, hs0, hs1⟩
  · rintro ⟨hζ, hs0, hs1⟩
    have h0 : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have h1 : (1 - s).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hΛ : completedRiemannZeta s = 0 :=
      (riemannZeta_eq_zero_iff_completed_of_strip hs0).mp hζ
    rw [← completedRiemannZeta_one_sub] at hΛ
    exact ⟨(riemannZeta_eq_zero_iff_completed_of_strip h0).mpr hΛ, h0, h1⟩

private lemma rpow_isBigO_of_le {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    (fun x : ℝ ↦ x ^ β₁) =O[atTop] (fun x : ℝ ↦ x ^ β₂) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 _),
    abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx hβ

private lemma psi_sub_theta_isBigO_rpow_half_add {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  have hsqrt : Real.sqrt =O[atTop] (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
    refine (rpow_isBigO_of_le (β₁ := 1 / 2) (β₂ := 1 / 2 + ε) (by linarith)).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    exact (Real.sqrt_eq_rpow x).symm
  exact Chebyshev.isBigO_psi_sub_theta_sqrt.trans hsqrt

private lemma rpow_isLittleO_rpow_of_lt {α β : ℝ} (hαβ : α < β) :
    (fun x : ℝ ↦ x ^ α) =o[atTop] (fun x : ℝ ↦ x ^ β) := by
  rw [isLittleO_iff_tendsto']
  · refine (tendsto_rpow_neg_atTop (y := β - α) (by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_sub hx, show α - β = -(β - α) by ring]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx β).ne'

private lemma not_psi_sub_theta_isBigO_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ¬((fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop] (fun x : ℝ ↦ x ^ α)) := by
  intro hO
  have ho : (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =o[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    hO.trans_isLittleO (rpow_isLittleO_rpow_of_lt hα)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound := ho.bound (half_pos hlog2)
  rw [eventually_atTop] at hbound
  obtain ⟨X₀, hX₀⟩ := hbound
  obtain ⟨m, hmX⟩ := exists_nat_ge (max X₀ 7)
  have hm7 : 7 ≤ m := by
    have : (7 : ℝ) ≤ (m : ℝ) := le_trans (le_max_right X₀ 7) hmX
    exact_mod_cast this
  have hm_real7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hsq_ge_m : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hsq_ge_X : X₀ ≤ (m : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_left X₀ 7) hmX) hsq_ge_m
  have h_upper := hX₀ ((m : ℝ) ^ 2) hsq_ge_X
  have h_rpow_sq : ((m : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (m : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hm_nonneg]
  have h_rpow_inv : ((m : ℝ) ^ 2) ^ (2 : ℝ)⁻¹ = (m : ℝ) := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, h_rpow_sq]
  have h_cp := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi (x := (m : ℝ) ^ 2) (by positivity)
  have h_p3 : 0 ≤ Chebyshev.psi (((m : ℝ) ^ 2) ^ (3 : ℝ)⁻¹) := Chebyshev.psi_nonneg _
  have h_p7 : 0 ≤ Chebyshev.psi (((m : ℝ) ^ 2) ^ (7 : ℝ)⁻¹) := Chebyshev.psi_nonneg _
  have h_pm : (m : ℝ) * Real.log 2 ≤ Chebyshev.psi (m : ℝ) :=
    Chebyshev.psi_ge_of_seven_le hm7
  rw [h_rpow_inv] at h_cp
  have h_lower : (m : ℝ) * Real.log 2 ≤ Chebyshev.psi ((m : ℝ) ^ 2) - Chebyshev.theta ((m : ℝ) ^ 2) := by
    linarith
  rw [h_rpow_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm_nonneg] at h_upper
  have h_le_abs :
      Chebyshev.psi ((m : ℝ) ^ 2) - Chebyshev.theta ((m : ℝ) ^ 2) ≤
        |Chebyshev.psi ((m : ℝ) ^ 2) - Chebyshev.theta ((m : ℝ) ^ 2)| :=
    le_abs_self _
  nlinarith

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
  refine ⟨?_, ?_, ?_, ?_, riemannZeta_residue_one, riemannZeta_one_ne_zero, ?_, ?_⟩
  · constructor
    · intro hRH s ⟨h0, htriv, h1⟩
      exact hRH s h0 htriv h1
    · intro hRH s h0 htriv h1
      exact hRH s ⟨h0, htriv, h1⟩
  · intro n
    refine ⟨riemannZeta_neg_two_mul_nat_add_one n, ?_, neg_two_mul_nat_add_one_ne_one n⟩
    rw [neg_two_mul_nat_add_one_re]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro hNaive
    have h0 := riemannZeta_neg_two_mul_nat_add_one 0
    have hre := hNaive (-2 * ((0 : ℕ) + 1 : ℂ)) h0
    rw [neg_two_mul_nat_add_one_re] at hre
    norm_num at hre
  · intro hNaive
    have h0 := riemannZeta_neg_two_mul_nat_add_one 0
    have hre := hNaive (-2 * ((0 : ℕ) + 1 : ℂ)) h0 (neg_two_mul_nat_add_one_ne_one 0)
    rw [neg_two_mul_nat_add_one_re] at hre
    norm_num at hre
  · intro ζ_alt hEq
    constructor
    · intro hAlt s h0 htriv h1
      exact hAlt s ((hEq s h1).trans h0) htriv h1
    · intro hRH s h0 htriv h1
      exact hRH s ((hEq s h1).symm.trans h0) htriv h1
  · intro hNoPole
    have hupd : Function.update riemannZeta 1 0 1 = 0 := Function.update_self 1 0 riemannZeta
    have hnot_triv : ¬∃ n : ℕ, (1 : ℂ) = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      exact neg_two_mul_nat_add_one_ne_one n hn.symm
    have hre := hNoPole 1 hupd hnot_triv
    norm_num at hre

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
  refine ⟨fun s hs ↦ riemannZeta_ne_zero_of_one_le_re hs,
    fun s hs ↦ riemannZeta_eq_zero_iff_of_re_nonpos hs,
    nontrivial_zero_iff_critical_strip, ?_⟩
  intro hRH
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨_, h0, h1⟩ := (nontrivial_zero_iff_critical_strip ρ).mp hρ
    exact ⟨h0, h1, hRH ρ hρ.1 hρ.2.1 hρ.2.2⟩
  · intro s hs hζ
    rcases lt_or_ge s.re 1 with hlt1 | hge1
    · have hnt : IsNontrivialZetaZero s :=
        (nontrivial_zero_iff_critical_strip s).mpr ⟨hζ, by linarith, hlt1⟩
      have hhalf := hRH s hnt.1 hnt.2.1 hnt.2.2
      linarith
    · exact riemannZeta_ne_zero_of_one_le_re hge1 hζ
  · intro s h0 hlt hζ
    have hnt : IsNontrivialZetaZero s :=
      (nontrivial_zero_iff_critical_strip s).mpr ⟨hζ, h0, by linarith⟩
    have hhalf := hRH s hnt.1 hnt.2.1 hnt.2.2
    linarith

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨riemannZeta_conj s, Complex.conj_re s, ?_, isNontrivialZetaZero_conj_iff s⟩
    rw [riemannZeta_conj, map_eq_zero]
  · intro s
    exact ⟨completedRiemannZeta_one_sub s,
      completedRiemannZeta₀_one_sub s,
      completedRiemannZeta_conj s⟩
  · intro s
    exact ⟨isNontrivialZetaZero_one_sub_iff s,
      (isNontrivialZetaZero_one_sub_iff (conj s)).trans (isNontrivialZetaZero_conj_iff s)⟩
  · intro s
    constructor
    · intro h
      have hre : (1 - conj s).re = s.re := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
      linarith
    · intro hre
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
        linarith
      · simp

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
  have hStrip : ∀ θ : ℝ, ZeroFreeHalfPlane θ →
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ → 1 - θ ≤ ρ.re ∧ ρ.re ≤ θ := by
    intro θ hZF ρ hρ
    have h_hi : ρ.re ≤ θ := hZF ρ hρ
    have h_sym : IsNontrivialZetaZero (1 - ρ) := (isNontrivialZetaZero_one_sub_iff ρ).mpr hρ
    have h_lo_raw : (1 - ρ).re ≤ θ := hZF (1 - ρ) h_sym
    simp only [Complex.sub_re, Complex.one_re] at h_lo_raw
    exact ⟨by linarith, h_hi⟩
  refine ⟨?_, hStrip, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hRH s hs
      have heq := hRH s hs.1 hs.2.1 hs.2.2
      linarith
    · intro hZF s h0 htriv h1
      obtain ⟨hlo, hhi⟩ := hStrip (1 / 2) hZF s ⟨h0, htriv, h1⟩
      linarith
  · intro θ ⟨ρ, hρ⟩ hZF
    obtain ⟨hlo, hhi⟩ := hStrip θ hZF ρ hρ
    linarith
  · intro θ₁ θ₂ h12 hZF s hs
    exact le_trans (hZF s hs) h12
  · intro s hs
    exact le_of_lt ((nontrivial_zero_iff_critical_strip s).mp hs).2.2
  · intro θ hhalf hlt1
    let z₁ : ℂ := ⟨θ, 1⟩
    let z₂ : ℂ := ⟨θ, -1⟩
    let z₃ : ℂ := ⟨1 - θ, 1⟩
    let z₄ : ℂ := ⟨1 - θ, -1⟩
    refine ⟨{z₁, z₂, z₃, z₄}, by simp, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          exact ⟨by dsimp [z₁, z₂, z₃, z₄]; linarith, by dsimp [z₁, z₂, z₃, z₄]; linarith⟩
      · intro s hs
        rcases hs with rfl | rfl | rfl | rfl
        · right; right; right; apply Complex.ext <;> simp [z₁, z₄]
        · right; right; left; apply Complex.ext <;> simp [z₂, z₃]
        · right; left; apply Complex.ext <;> simp [z₃, z₂]
        · left; apply Complex.ext <;> simp [z₄, z₁]
      · intro s hs
        rcases hs with rfl | rfl | rfl | rfl
        · right; left; apply Complex.ext <;> simp [z₁, z₂]
        · left; apply Complex.ext <;> simp [z₂, z₁]
        · right; right; right; apply Complex.ext <;> simp [z₃, z₄]
        · right; right; left; apply Complex.ext <;> simp [z₄, z₃]
    · intro s hs
      rcases hs with rfl | rfl | rfl | rfl <;>
        (dsimp [z₁, z₂, z₃, z₄]; linarith)
    · intro θ' hlt hBound
      have hz₁ : z₁.re ≤ θ' := hBound z₁ (by simp)
      dsimp [z₁] at hz₁
      linarith
    · intro hHalfBound
      have hz₁ : z₁.re ≤ 1 / 2 := hHalfBound z₁ (by simp)
      dsimp [z₁] at hz₁
      linarith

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
  refine ⟨?_, ?_, ?_, Chebyshev.isBigO_psi_sub_theta_sqrt, ?_, ?_⟩
  · intro θ
    constructor
    · rcases le_total θ (1 / 2) with h | h
      · exact le_trans (by linarith : (1 / 2 : ℝ) ≤ 1 - θ) (le_max_right θ (1 - θ))
      · exact le_trans h (le_max_left θ (1 - θ))
    · constructor
      · intro hmax
        have h1 : θ ≤ 1 / 2 := by rw [← hmax]; exact le_max_left θ (1 - θ)
        have h2 : 1 - θ ≤ 1 / 2 := by rw [← hmax]; exact le_max_right θ (1 - θ)
        linarith
      · rintro rfl
        norm_num
  · intro α₁ α₂ h12 hB ε hε
    exact (hB ε hε).trans (rpow_isBigO_of_le (by linarith))
  · intro θ hθ hB
    have hmax : max θ (1 - θ) = 1 / 2 := by rw [hθ]; norm_num
    rwa [hmax] at hB
  · intro θ hθ
    constructor
    · intro hPsi ε hε
      have hDiff : (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop]
          (fun x : ℝ ↦ x ^ (θ + ε)) :=
        (psi_sub_theta_isBigO_rpow_half_add hε).trans (rpow_isBigO_of_le (by linarith))
      refine ((hPsi ε hε).sub hDiff).congr' ?_ .rfl
      filter_upwards with x
      ring
    · intro hTheta ε hε
      have hDiff : (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop]
          (fun x : ℝ ↦ x ^ (θ + ε)) :=
        (psi_sub_theta_isBigO_rpow_half_add hε).trans (rpow_isBigO_of_le (by linarith))
      refine ((hTheta ε hε).add hDiff).congr' ?_ .rfl
      filter_upwards with x
      ring
  · intro α hα
    have hNotO := not_psi_sub_theta_isBigO_of_lt_half hα
    refine ⟨hNotO, ?_⟩
    rintro ⟨hPsi, hTheta⟩
    let ε : ℝ := (1 / 2 - α) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hαε : α + ε < 1 / 2 := by dsimp [ε]; linarith
    have hComb : (fun x : ℝ ↦ Chebyshev.psi x - Chebyshev.theta x) =O[atTop]
        (fun x : ℝ ↦ x ^ (α + ε)) := by
      refine ((hPsi ε hε).sub (hTheta ε hε)).congr' ?_ .rfl
      filter_upwards with x
      ring
    exact not_psi_sub_theta_isBigO_of_lt_half hαε hComb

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
  refine ⟨?_, ?_, Chebyshev.isEquivalent_psi_id, Chebyshev.isEquivalent_theta_id⟩
  · intro S hS
    refine (hS.inter_riemannZetaZeros_finite).subset ?_
    intro ρ ⟨hρS, hρZ⟩
    exact ⟨hρS, hρZ.1⟩
  · intro s hs
    exact ⟨zeta_eq_tsum_one_div_nat_add_one_cpow hs, riemannZeta_eulerProduct_tprod hs⟩

end RiemannHypothesisSpecExposition
