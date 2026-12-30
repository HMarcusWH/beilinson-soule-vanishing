module

public import BeilinsonSoule.WebJets

/-!
Removing a power of a tangent form from a family of moment equations.
The homogeneous coefficient array is indexed by the exponent of Y.
After all the powers are removed, the only freedom consists of
two homogeneous polynomials, corresponding to a common change of coordinates.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Web

open Finset

variable {F I : Type*} [Field F]

/-- If X M_k + Y M_{k+1} vanishes along a long enough interval
then every M_k on that interval, including the last one, is zero. -/
theorem cancelXY (M : ℕ → ℕ → F) (n : ℕ)
    (bound : ∀ k t, n < t → M k t = 0)
    (first : ∀ k, k ≤ n → M k 0 = 0)
    (step : ∀ k t, k ≤ n → M k (t+1) + M (k+1) t = 0) :
    ∀ k t, k ≤ n+1 → M k t = 0 := by
  have triangle : ∀ t k, t+k ≤ n → M k t = 0 := by
    intro t
    induction t with
    | zero => intro k hk; exact first k (by omega)
    | succ t ih =>
      intro k hk
      rw [eq_neg_of_add_eq_zero_left (step k t (by omega)), ih _ (by omega), neg_zero]
  intro k
  induction k with
  | zero =>
    intro t _
    by_cases h : n < t
    · exact bound 0 t h
    · exact triangle _ _ (by omega)
  | succ k ih =>
    intro t hk
    rw [eq_neg_of_add_eq_zero_right (step k t (by omega)), ih _ (by omega), neg_zero]

/-- The coefficient of X^(m+b-t) Y^t in (X+xY)^b P, with P of degree m. -/
def liftCoeff (x : F) (P : ℕ → F) : ℕ → ℕ → F
  | 0, t => P t
  | b+1, 0 => liftCoeff x P b 0
  | b+1, t+1 => liftCoeff x P b (t+1) + x * liftCoeff x P b t

theorem liftDegree (x : F) (P : ℕ → F) (m : ℕ) (h : ∀ t, m < t → P t = 0) :
    ∀ b t, m+b < t → liftCoeff x P b t = 0 := by
  intro b
  induction b with
  | zero => simpa [liftCoeff]
  | succ b ih =>
    rintro (_|t) ht
    · omega
    · rw [liftCoeff, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

/-- Moment in the tangent slope of a lifted coefficient. -/
def coeffMoment (s : Finset I) (x c : I → F) (P : I → ℕ → F) (b k t : ℕ) :=
  ∑ i ∈ s, c i * liftCoeff (x i) (P i) b t * x i ^ k

theorem cancelPower (s : Finset I) (x c : I → F) (P : I → ℕ → F) (m : ℕ)
    (deg : ∀ i ∈ s, ∀ t, m < t → P i t = 0)
    (b n : ℕ) (big : b = 0 ∨ m+b ≤ n+1)
    (h : ∀ k t, k ≤ n → coeffMoment s x c P b k t = 0) :
    ∀ k t, k ≤ n+b → ∑ i ∈ s, c i * P i t * x i ^ k = 0 := by
  induction b generalizing n with
  | zero => simpa [coeffMoment, liftCoeff] using h
  | succ b ih =>
    have enough : m+b ≤ n := by omega
    rw [show n+(b+1) = n+1+b by omega]
    apply ih (n+1) (by omega)
    apply cancelXY
    · intro k t ht
      unfold coeffMoment
      apply sum_eq_zero
      intro i hi
      rw [liftDegree (x i) (P i) m (deg i hi) b t (by omega), mul_zero, zero_mul]
    · intro k hk
      simpa only [coeffMoment, liftCoeff] using h k 0 hk
    · intro k t hk
      rw [← h k (t+1) hk]
      unfold coeffMoment
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [liftCoeff, pow_succ]
      ring

/-- Two values determine an array having its first d moments equal to zero
against a nonvanishing family of weights with d+1 zero moments. -/
theorem affineSlope (s : Finset I) (x c z : I → F) (d : ℕ) (card : s.card = d+2)
    (hx : Function.Injective x) (hc : ∀ i ∈ s, c i ≠ 0)
    (h : ∀ k, k ≤ d → ∑ i ∈ s, c i * x i ^ k = 0)
    (g : ∀ k, k < d → ∑ i ∈ s, c i * z i * x i ^ k = 0) :
    ∃ a b : F, ∀ i ∈ s, z i = a + x i * b := by
  classical
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  let b := (z i - z j) / (x i - x j)
  let a := z i - x i * b
  let r (l : I) := c l * (z l - (a + x l * b))
  have hi' : r i = 0 := by dsimp [r, a]; ring
  have hj' : r j = 0 := by
    have ne := sub_ne_zero.mpr (hx.ne diff)
    have he : b * (x i - x j) = z i - z j := div_mul_cancel₀ _ ne
    have eq : z j = a + x j * b := by
      calc
        _ = z i - (z i - z j) := by ring
        _ = _ := by rw [← he]; dsimp [a]; ring
    dsimp [r]
    rw [eq, sub_self, mul_zero]
  have hj₁ : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm diff,hj⟩
  have zero : ∀ l ∈ (s.erase i).erase j, r l = 0 := by
    apply moments _ x hx
    intro k hk
    rw [card_erase_of_mem hj₁, card_erase_of_mem hi] at hk
    have kd : k < d := by omega
    have H : ∑ l ∈ s, r l * x l ^ k = 0 := by
      calc
        _ = ∑ l ∈ s, (c l * z l * x l ^ k -
            a * (c l * x l ^ k) - b * (c l * x l ^ (k+1))) := by
          apply sum_congr rfl
          intro l _
          dsimp [r]
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, g k kd,
            h k (by omega), h (k+1) kd]
          ring
    rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hj₁, hi', hj', zero_mul,
      zero_mul, add_zero, add_zero] at H
    exact H
  refine ⟨a,b,?_⟩
  intro l hl
  have hh : r l = 0 := by
    by_cases e : l = i
    · exact e.symm ▸ hi'
    by_cases f : l = j
    · exact f.symm ▸ hj'
    exact zero l (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hl⟩⟩)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hc l hl))

/-- The moment obstruction in a single nonrepeated tuple of powers forces
the residual perturbations to come from one change of coordinates. -/
theorem commonChange (s : Finset I) (x c : I → F) (P : I → ℕ → F) (d b m : ℕ)
    (card : s.card = d+2) (hx : Function.Injective x) (hc : ∀ i ∈ s, c i ≠ 0)
    (h : ∀ k, k ≤ d → ∑ i ∈ s, c i * x i ^ k = 0)
    (deg : ∀ i ∈ s, ∀ t, m < t → P i t = 0)
    (hd : 0 < d) (big : b = 0 ∨ m+2*b ≤ d)
    (g : ∀ k t, k < d-b → coeffMoment s x c P b k t = 0) :
    ∀ t, ∃ A B : F, ∀ i ∈ s, P i t = A + x i * B := by
  have hg := cancelPower s x c P m deg b (d-b-1) (by omega)
    (fun k t hk => g k t (by omega))
  intro t
  exact affineSlope s x c (fun i => P i t) d card hx hc h (fun k hk => hg k t (by omega))

/-- A slot j=b+1 moves strictly beyond p and satisfies the size
condition except at the single quadratic comparison for exterior squares. -/
theorem chooseSlot (p m d : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m)
    (hd : 2*d = p*(p+1)) (h : 3 ≤ p ∨ 3 ≤ m) :
    ∃ b : ℕ, b < p ∧ p < b+m ∧ (b = 0 ∨ m+2*b ≤ d) := by
  by_cases h₁ : p < m
  · exact ⟨0,by omega,by omega,Or.inl rfl⟩
  have hp₃ : 3 ≤ p := by omega
  have le : p*4 ≤ p*(p+1) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨p+1-m,by omega,by omega,Or.inr (by omega)⟩

/-- At the exceptional quadratic step keep the last two independent
forms as X and Y.  The weighted corrections U,V satisfy
X²∧U + Y²∧V = 0.  Their quotient by separate reparametrizations
has exactly one free coefficient. -/
theorem quadratic (u v : Fin 3 → F)
    (h₁ : u 1 = 0) (h₂ : u 2 - v 0 = 0) (h₃ : -v 1 = 0) :
    ∃! c : F, u 1 = 0 ∧ v 1 = 0 ∧ u 2 = c ∧ v 0 = c := by
  refine ⟨u 2, ⟨h₁,neg_eq_zero.mp h₃,rfl,(sub_eq_zero.mp h₂).symm⟩,?_⟩
  intro t ht
  exact ht.2.2.1.symm

/-- Image test valid for every integral shear and every residual entry. -/
theorem chartImage (a n u v : ℤ) :
    (∃ x y : ℤ, x + a*y = u ∧ n*y = v) ↔ n ∣ v := by
  constructor
  · rintro ⟨_,y,_,hy⟩
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨u-a*y,y,sub_add_cancel _ _,hy.symm⟩

theorem chartUnit (n : ℤ) :
    (∃ x y : ℤ, x + (36-2*n)*y = 0 ∧ n*y = 1) ↔ n = 1 ∨ n = -1 := by
  rw [chartImage, ← isUnit_iff_dvd_one, Int.isUnit_iff]

end BeilinsonSoule.Web
