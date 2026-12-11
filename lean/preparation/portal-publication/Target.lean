import Mathlib

def wishpool_target_prop : Prop :=
  let hasDefiningEquation : PowerSeries ℤ → Prop := fun A =>
    let tail : ℕ → ℕ → PowerSeries ℤ := fun depth =>
      Nat.rec (motive := fun _ => ℕ → PowerSeries ℤ)
        (fun _ => A)
        (fun _ previous j =>
          A - PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) ^ 2) * PowerSeries.X *
            PowerSeries.invOfUnit (previous (j + 1)) 1)
        depth
    PowerSeries.constantCoeff A = 1 ∧
      ∀ d n : ℕ, n ≤ d + 1 →
        PowerSeries.coeff n (1 : PowerSeries ℤ) =
          PowerSeries.coeff n (A - PowerSeries.X * PowerSeries.invOfUnit (tail d 1) 1)
  let stanleyTerm : ℕ → ℕ := fun k =>
    2 * ((k - 1) % 2) +
      (Finset.range (k - 1)).sum (fun i => ((k - 1) / 2 ^ (i + 1) % 2) * 3 ^ (i + 1))
  (∃! A : PowerSeries ℤ, hasDefiningEquation A) ∧
    ∀ A : PowerSeries ℤ, hasDefiningEquation A →
      ∀ n : ℕ, 0 < n →
        (PowerSeries.coeff n A % 3 = 2 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = stanleyTerm k)
