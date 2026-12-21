/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All six public flagship theorems in `Solution.lean` depend strictly on standard Lean axioms
   inside `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share byte-for-byte identical public definition blocks from
   `@[expose] public section` through `ThetaPrimeErrorBound`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``RiemannHypothesisSpecExposition.t1_mathlib_riemannHypothesis_guard_audit,
    ``RiemannHypothesisSpecExposition.t2_half_plane_nonvanishing_and_critical_strip_localization,
    ``RiemannHypothesisSpecExposition.t3_functional_equation_and_conjugation_zero_symmetries,
    ``RiemannHypothesisSpecExposition.t4_quasi_riemann_zero_free_half_plane_lattice,
    ``RiemannHypothesisSpecExposition.t5_prime_error_exponent_transfer_and_sqrt_barrier,
    ``RiemannHypothesisSpecExposition.t6_compact_zero_finiteness_and_dirichlet_euler_anchor
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let sectionAnchor := "@[expose] public section"
  let defMarker :=
    "    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] (fun x : ℝ ↦ x ^ (α + ε))"
  let chalTail := (chalSrc.splitOn sectionAnchor).drop 1
  let solTail := (solSrc.splitOn sectionAnchor).drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `@[expose] public section` block"

#check RiemannHypothesisSpecExposition.t1_mathlib_riemannHypothesis_guard_audit
#check RiemannHypothesisSpecExposition.t2_half_plane_nonvanishing_and_critical_strip_localization
#check RiemannHypothesisSpecExposition.t3_functional_equation_and_conjugation_zero_symmetries
#check RiemannHypothesisSpecExposition.t4_quasi_riemann_zero_free_half_plane_lattice
#check RiemannHypothesisSpecExposition.t5_prime_error_exponent_transfer_and_sqrt_barrier
#check RiemannHypothesisSpecExposition.t6_compact_zero_finiteness_and_dirichlet_euler_anchor
