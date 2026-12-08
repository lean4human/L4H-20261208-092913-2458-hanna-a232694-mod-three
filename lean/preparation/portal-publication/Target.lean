import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Factorial.Basic

open PowerSeries

/-- The normalized rational formal series equation in OEIS A232694. -/
def HannaA232694ModThree.IsSolution (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧
    PowerSeries.derivative (R := ℚ) A =
      A.subst (X * (PowerSeries.derivative (R := ℚ) A) ^ 4)

/-- A normalized series exists, and its integer EGF coefficients are divisible by 3 from index 3. -/
def wishpool_target_prop : Prop :=
  (∃ A : PowerSeries ℚ, HannaA232694ModThree.IsSolution A) ∧
    ∀ A : PowerSeries ℚ, HannaA232694ModThree.IsSolution A →
      ∃ a : ℕ → ℤ,
        (∀ n : ℕ, (n.factorial : ℚ) * coeff n A = (a n : ℚ)) ∧
        (∀ n : ℕ, 3 ≤ n → (3 : ℤ) ∣ a n)
