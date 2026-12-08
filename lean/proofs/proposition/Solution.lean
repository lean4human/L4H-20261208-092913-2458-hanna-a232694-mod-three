-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232694Congruences

open PowerSeries
open D5.S1.Recurrence.Invariants
open D5.S1.Recurrence.Residue
open HannaEGFMachinery (sourceRhs)

/-- Integrate the right-hand side coefficientwise with prescribed initial coefficient one. -/
private noncomputable def hannaA232694Step (A : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun
    | 0 => 1
    | n + 1 => coeff n (sourceRhs A 4 1 false) / ((n : ℚ) + 1)

private theorem hannaA232694Step_contract {d : ℕ} {F G : PowerSeries ℚ} (hd : 1 ≤ d)
    (h : UnitReversionSquareParity.Agree d F G) :
    UnitReversionSquareParity.Agree (d + 1) (hannaA232694Step F) (hannaA232694Step G) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hDerivative : UnitReversionSquareParity.Agree k
      (PowerSeries.derivative (R := ℚ) F) (PowerSeries.derivative (R := ℚ) G) := by
    intro n hn
    rw [coeff_derivative, coeff_derivative, h (n + 1) (by omega)]
  have hArgument := UnitReversionSquareParity.agree_X
    (UnitReversionSquareParity.agree_pow hDerivative 4)
  have hRhs : UnitReversionSquareParity.Agree (k + 1)
      (sourceRhs F 4 1 false) (sourceRhs G 4 1 false) := by
    simpa only [sourceRhs, Bool.false_eq_true, ite_false, pow_one,
      UnitReversionSquareParity.Agree, CompositionalIterateCongruence.Agree] using
      (CompositionalIterateCongruence.agree_subst (by simp) (by simp) h hArgument)
  intro n hn
  cases n with
  | zero => simp [hannaA232694Step]
  | succ n => simp only [hannaA232694Step, coeff_mk, hRhs n (by omega)]

private theorem hannaA232694Normalized :
    ∃ A : PowerSeries ℚ, HannaA232694ModThree.IsSolution A := by
  obtain ⟨A, hZero, hFixed, _⟩ := PowerSeriesNormalizedContraction.exists_unique_fixed
    hannaA232694Step (by intro F _; simp [hannaA232694Step])
    (fun hd _ _ h => hannaA232694Step_contract hd h)
  refine ⟨A, hZero, ?_⟩
  have hEquation : PowerSeries.derivative (R := ℚ) A = sourceRhs A 4 1 false := by
    ext n
    rw [coeff_derivative]
    have hCoeff := congrArg (coeff (n + 1)) hFixed
    simp only [hannaA232694Step, coeff_mk] at hCoeff
    rw [hCoeff, div_mul_cancel₀ _ (by positivity : (n : ℚ) + 1 ≠ 0)]
  simpa [sourceRhs] using hEquation

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨hannaA232694Normalized, ?_⟩
  intro A hA
  obtain ⟨a, hCoeff, hModThree, _⟩ := HannaA232694Congruences.result A hA
  exact ⟨a, hCoeff, hModThree⟩
