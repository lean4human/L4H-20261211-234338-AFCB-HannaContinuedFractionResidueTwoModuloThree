-- trureturing-ref: 17f9291b38539eee5027e60fa1c88079a7a7191f
-- Paul D. Hanna proposed the classification in OEIS A338636.
-- The reduction modulo three follows Lien-Hung Su’s written solution.
-- The TrureTuring module supplies the normalized generating series and its uniqueness.
import Target
import D5.S1.Recurrence.Residue.ContinuedFractionOddSquare
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Nat.Log

open PowerSeries
open D5.S1.Recurrence.Residue.ContinuedFractionOddSquare

def HannaDefines (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 1 ∧
  ∀ d n : ℕ, n ≤ d + 1 →
    coeff n (1 : PowerSeries ℤ) = coeff n (A - X * invOfUnit (finiteTail A 1 d) 1)

theorem hannaDefines_unique : ∃! A : PowerSeries ℤ, HannaDefines A := by
  exact ⟨generatingSeries, ⟨generating_equation.1, generating_equation.2.2⟩,
    fun A hA => generating_unique A hA.1 hA.2⟩

noncomputable def hannaFiniteTailSyntax (A : PowerSeries ℤ) (depth : ℕ) : ℕ → PowerSeries ℤ :=
  Nat.rec (motive := fun _ => ℕ → PowerSeries ℤ)
    (fun _ => A)
    (fun _ previous j =>
      A - C (((2 * j + 1 : ℕ) : ℤ) ^ 2) * X * invOfUnit (previous (j+1)) 1)
    depth

theorem hannaFiniteTailSyntax_eq (A : PowerSeries ℤ) (depth j : ℕ) :
    hannaFiniteTailSyntax A depth j = finiteTail A j depth := by
  induction depth generalizing j with
  | zero => rfl
  | succ d ih =>
    change A - C ((((2*j+1 : ℕ) : ℤ))^2) * X *
      invOfUnit (hannaFiniteTailSyntax A d (j+1)) 1 = _
    rw [ih, finiteTail]

theorem hannaModThree_quadratic (A : PowerSeries ℤ) (hA : HannaDefines A) :
    let F := A.map (Int.castRingHom (ZMod 3))
    constantCoeff F = 1 ∧ F^2 - F = X := by
  let f := Int.castRingHom (ZMod 3)
  let F := A.map f
  have h₀ : constantCoeff F = 1 := by
    change constantCoeff (A.map f) = 1
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hA.1, map_one]
  have htail (d : ℕ) : (finiteTail A 1 (d+1)).map f = F := by
    have hz : f (((2 * 1 + 1 : ℕ) : ℤ)^2) = 0 := by decide
    simp only [finiteTail, map_sub, map_mul, PowerSeries.map_C, hz, map_zero, zero_mul, sub_zero, F]
  have htail0 (d : ℕ) : constantCoeff (finiteTail A 1 (d+1)) = 1 := by
    simp [finiteTail, hA.1]
  have heq : (1 : PowerSeries (ZMod 3)) = F - X * invOfUnit F 1 := by
    ext n
    have h := congrArg f (hA.2 (n+1) n (by omega))
    rw [← coeff_map, ← coeff_map] at h
    rw [map_one, map_sub, map_mul, PowerSeries.map_X,
      D5.S1.Recurrence.Residue.ContinuedFractionOddSquare.map_inverse f _ (htail0 n),
      htail n] at h
    exact h
  refine ⟨h₀, ?_⟩
  have hmul := congrArg (fun z : PowerSeries (ZMod 3) => F*z) heq
  simp only [mul_one, mul_sub] at hmul
  rw [show F * (X * invOfUnit F 1) = X * (F * invOfUnit F 1) by ring,
    PowerSeries.mul_invOfUnit F 1 h₀, mul_one] at hmul
  linear_combination -hmul


open PowerSeries
open scoped Classical

private theorem frobenius_identity_zmod3 :
    frobenius (ZMod 3) 3 = RingHom.id (ZMod 3) := by
  ext z
  change z ^ 3 = z
  exact ZMod.pow_card z

private theorem expand_cube_zmod3 (P : PowerSeries (ZMod 3)) :
    P.expand 3 (by decide) = P ^ 3 := by
  simpa [frobenius_identity_zmod3] using
    (PowerSeries.map_frobenius_expand (R := ZMod 3) (p := 3) (by decide) (f := P))

theorem hannaModThree_DigitalKernel (B : PowerSeries (ZMod 3))
    (h₀ : constantCoeff B = 1) (hsq : B ^ 2 = 1 + X) :
    ∃ P : PowerSeries (ZMod 3), constantCoeff P = 1 ∧
      B = (1 + X) * P ∧ P = (1 + X) * P.expand 3 (by decide) := by
  let P := invOfUnit B 1
  have hInv : B * P = 1 := PowerSeries.mul_invOfUnit B 1 h₀
  refine ⟨P, ?_, ?_, ?_⟩
  · simp [P]
  · rw [← hsq]
    calc
      B = B * (B * P) := by rw [hInv, mul_one]
      _ = B^2 * P := by ring
  · rw [expand_cube_zmod3, ← hsq]
    calc
      P = (B * P)^2 * P := by rw [hInv, one_pow, one_mul]
      _ = B^2 * P^3 := by ring


theorem hannaModThree_coeffRecurrence (P : PowerSeries (ZMod 3))
    (hP : P = (1+X)*P.expand 3 (by decide)) (m : ℕ) :
    coeff (3*m) P = coeff m P ∧
    coeff (3*m+1) P = coeff m P ∧ coeff (3*m+2) P = 0 := by
  constructor
  · nth_rw 1 [hP]
    rw [add_mul, one_mul, map_add, coeff_expand_mul]
    cases m with
    | zero => simp
    | succ m =>
      have eq : 3*(m+1) = (3*m+2)+1 := by omega
      rw [eq, coeff_succ_X_mul, coeff_expand_of_not_dvd 3 (by decide) _ (by omega)]
      simp
  · constructor
    · nth_rw 1 [hP]
      rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_expand_mul,
        coeff_expand_of_not_dvd 3 (by decide) _ (by omega), zero_add]
    · nth_rw 1 [hP]
      rw [add_mul, one_mul, map_add, show 3*m+2 = (3*m+1)+1 by omega, coeff_succ_X_mul]
      rw [coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
        coeff_expand_of_not_dvd 3 (by decide) _ (by omega), add_zero]


open scoped BigOperators

def hannaBinaryTernary (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (m / 2^j % 2) * 3^j

private theorem truncateDigits (m len : ℕ) (h : m ≤ len) :
    (∑ j ∈ Finset.range len, (m / 2^j % 2) * 3^j) = hannaBinaryTernary m := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  have hle : m ≤ j := by simpa [Finset.mem_range] using hj
  have hlt := hle.trans_lt (Nat.lt_two_pow_self (n := j))
  simp [Nat.div_eq_of_lt hlt]

theorem hannaBinaryTernary_shifted (m : ℕ) :
    (∑ j ∈ Finset.range m, (m / 2^(j+1) % 2) * 3^(j+1)) =
      3 * hannaBinaryTernary (m/2) := by
  rw [← truncateDigits (m/2) m (Nat.div_le_self _ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ (2:ℕ), Nat.mul_comm (2^j) 2, ← Nat.div_div_eq_div_mul, pow_succ (3:ℕ)]
  ring

theorem hannaBinaryTernary_step (m : ℕ) :
    hannaBinaryTernary m = m%2 + 3 * hannaBinaryTernary (m/2) := by
  cases m with
  | zero => simp [hannaBinaryTernary]
  | succ m =>
    nth_rw 1 [hannaBinaryTernary]
    rw [Finset.sum_range_succ']
    have h := hannaBinaryTernary_shifted (m+1)
    rw [Finset.sum_range_succ] at h
    have hzero : (m+1) / 2^(m+1) = 0 := Nat.div_eq_of_lt (Nat.lt_two_pow_self (n := m+1))
    simp only [hzero, Nat.zero_mod, zero_mul, add_zero] at h
    rw [h]
    simp
    omega


theorem hannaDigitRange (q r : ℕ) (hr : r < 3) :
    (∃ m, 3*q+r = hannaBinaryTernary m) ↔
      r ≤ 1 ∧ ∃ m, q = hannaBinaryTernary m := by
  constructor
  · rintro ⟨m,hm⟩
    rw [hannaBinaryTernary_step] at hm
    have hmod := Nat.mod_lt m (by decide : 0 < 2)
    exact ⟨by omega, ⟨m/2, by omega⟩⟩
  · rintro ⟨h, m, rfl⟩
    refine ⟨2*m+r, ?_⟩
    rw [hannaBinaryTernary_step (2*m+r), show (2*m+r)/2=m by omega,
      show (2*m+r)%2=r by omega]
    omega

theorem hannaDigitalCoefficient (P : PowerSeries (ZMod 3))
    (h₀ : constantCoeff P = 1) (hP : P = (1+X)*P.expand 3 (by decide))
    (n : ℕ) : coeff n P = if (∃ m, n = hannaBinaryTernary m) then 1 else 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have he : ∃ m, 0 = hannaBinaryTernary m := ⟨0, by simp [hannaBinaryTernary]⟩
      simp [coeff_zero_eq_constantCoeff, h₀, he]
    · have hsm : n/3 < n := by omega
      obtain ⟨e₀,e₁,e₂⟩ := hannaModThree_coeffRecurrence P hP (n/3)
      have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hn with ht | ht | ht
      · have eq : n = 3*(n/3)+0 := by omega
        nth_rw 1 [eq]
        rw [add_zero, e₀, ih _ hsm]
        conv_rhs => rw [eq, hannaDigitRange _ _ (by omega)]
        all_goals simp
      · have eq : n = 3*(n/3)+1 := by omega
        nth_rw 1 [eq]
        rw [e₁, ih _ hsm]
        conv_rhs => rw [eq, hannaDigitRange _ _ (by omega)]
        all_goals simp
      · have eq : n = 3*(n/3)+2 := by omega
        nth_rw 1 [eq]
        rw [e₂]
        conv_rhs => rw [eq, hannaDigitRange _ _ (by omega)]
        all_goals simp


theorem hannaResidueTwo_pattern (B : PowerSeries (ZMod 3)) (h₀ : constantCoeff B = 1)
    (hsq : B^2 = 1+X) (n : ℕ) (hn : 0 < n) :
    coeff n B = 1 ↔ (n%3 = 0 ∨ n%3 = 2) ∧ ∃ m, n/3 = hannaBinaryTernary m := by
  classical
  obtain ⟨P, hp₀, hB, hP⟩ := hannaModThree_DigitalKernel B h₀ hsq
  have sum (m : ℕ) : coeff (m+1) B = coeff (m+1) P + coeff m P := by
    rw [hB, add_mul, one_mul, map_add, coeff_succ_X_mul]
  let q := n/3
  obtain ⟨e₀,e₁,e₂⟩ := hannaModThree_coeffRecurrence P hP q
  have hDigit := hannaDigitalCoefficient P hp₀ hP q
  have hcases : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hcases with hr | hr | hr
  · have hq : 0 < q := by dsimp [q]; omega
    have hprev := (hannaModThree_coeffRecurrence P hP (q-1)).2.2
    have hn₀ : n = 3*q := by dsimp [q]; omega
    have hprev' : n-1 = 3*(q-1)+2 := by omega
    have coeffN : coeff n B = coeff n P + coeff (n-1) P := by
      simpa [show n-1+1=n by omega] using sum (n-1)
    rw [coeffN, hprev', hprev, add_zero, hn₀, e₀, hDigit]
    have hzero : (3*q)%3=0 := by omega
    have hdiv : (3*q)/3=q := by omega
    rw [hzero,hdiv]
    by_cases hd : ∃ m, q = hannaBinaryTernary m <;> simp [hd]
  · have he : n=3*q+1 := by dsimp [q]; omega
    rw [he, sum, e₁, e₀, hDigit]
    have hrem : (3*q+1)%3=1 := by omega
    rw [hrem]
    by_cases hd : ∃ m, q = hannaBinaryTernary m
    · simp [hd]
    · simp [hd]
  · have he : n=3*q+2 := by dsimp [q]; omega
    rw [he, show 3*q+2=(3*q+1)+1 by omega, sum, ← show 3*q+2=(3*q+1)+1 by omega,
      e₂,e₁,zero_add,hDigit]
    have hrem : (3*q+2)%3=2 := by omega
    have hdiv : (3*q+2)/3=q := by omega
    rw [hrem,hdiv]
    by_cases hd : ∃ m, q = hannaBinaryTernary m <;> simp [hd]


def hannaStanleyTerm (k : ℕ) : ℕ :=
  2*((k-1)%2) +
    (Finset.range (k-1)).sum (fun i => ((k-1)/2^(i+1)%2)*3^(i+1))

theorem hannaStanleyTerm_formula (k : ℕ) :
    hannaStanleyTerm k = 2 * ((k-1)%2) + 3*hannaBinaryTernary ((k-1)/2) := by
  unfold hannaStanleyTerm
  rw [hannaBinaryTernary_shifted]

theorem hannaStanleyTerm_pattern (n : ℕ) (hn : 0 < n) :
    ((n%3 = 0 ∨ n%3 = 2) ∧ ∃ m, n/3 = hannaBinaryTernary m) ↔
      ∃ k : ℕ, 2 ≤ k ∧ n = hannaStanleyTerm k := by
  constructor
  · rintro ⟨hres,m,hm⟩
    let bit := (n%3)/2
    let k := 2*m+bit+1
    have hb : bit ≤ 1 := by dsimp [bit]; omega
    have ht : n = hannaStanleyTerm k := by
      rw [hannaStanleyTerm_formula]
      have hdiv : (k-1)/2=m := by dsimp [k]; omega
      have hmod : (k-1)%2=bit := by dsimp [k]; omega
      rw [hdiv,hmod,← hm]
      dsimp [bit]
      omega
    refine ⟨k, ?_, ht⟩
    by_contra! h
    have hk : k = 1 := by dsimp [k] at *; omega
    rw [hk] at ht
    simp [hannaStanleyTerm] at ht
    omega
  · rintro ⟨k, hk, rfl⟩
    rw [hannaStanleyTerm_formula]
    have hbit := Nat.mod_lt (k-1) (by decide : 0 < 2)
    refine ⟨?_, ⟨(k-1)/2, ?_⟩⟩ <;> omega


def HannaSyntaxDefines (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 1 ∧
  ∀ d n : ℕ, n ≤ d+1 →
    coeff n (1 : PowerSeries ℤ) = coeff n (A-X*invOfUnit (hannaFiniteTailSyntax A d 1) 1)

theorem hannaSyntaxDefines_iff (A : PowerSeries ℤ) :
    HannaSyntaxDefines A ↔ HannaDefines A := by
  simp only [HannaSyntaxDefines, HannaDefines, hannaFiniteTailSyntax_eq]

theorem wishpool_solution : wishpool_target_prop := by
  change (∃! A : PowerSeries ℤ, HannaSyntaxDefines A) ∧
    ∀ A : PowerSeries ℤ, HannaSyntaxDefines A → ∀ n : ℕ, 0 < n →
      (coeff n A % 3 = 2 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = hannaStanleyTerm k)
  constructor
  · simpa only [hannaSyntaxDefines_iff] using hannaDefines_unique
  · intro A hA n hn
    let F := A.map (Int.castRingHom (ZMod 3))
    let B : PowerSeries (ZMod 3) := 2*F-1
    obtain ⟨hF, hquad⟩ := hannaModThree_quadratic A ((hannaSyntaxDefines_iff A).mp hA)
    change constantCoeff F = 1 at hF
    change F^2-F=X at hquad
    have hz : constantCoeff B = 1 := by
      have htwo : constantCoeff (2 : PowerSeries (ZMod 3)) = 2 := by
        change constantCoeff (C (2 : ZMod 3)) = 2
        simp
      simp only [B, map_sub, map_mul, map_one, htwo,hF,mul_one]
      decide
    have hfour : (4 : PowerSeries (ZMod 3)) = 1 := by
      change C (4 : ZMod 3) = C 1
      exact congrArg (C : ZMod 3 →+* PowerSeries (ZMod 3)) (by decide)
    have hsq : B^2 = 1+X := by
      calc
        B^2 = 1+4*(F^2-F) := by dsimp [B]; ring
        _ = 1+X := by rw [hquad,hfour,one_mul]
    have hbc : coeff n B = 2*coeff n F := by
      dsimp [B]
      rw [map_sub, coeff_ofNat_mul, coeff_one]
      simp [Nat.ne_of_gt hn]
    have hcast : (coeff n A % 3 = 2) ↔ coeff n F = 2 := by
      change (coeff n A % 3 = 2) ↔ ((coeff n A : ℤ) : ZMod 3) = 2
      exact (ZMod.intCast_eq_intCast_iff' (coeff n A) 2 3).symm
    have ht : ∀ x : ZMod 3, x = 2 ↔ 2*x = 1 := by decide
    rw [hcast, ht, ← hbc, hannaResidueTwo_pattern B hz hsq n hn, hannaStanleyTerm_pattern n hn]
