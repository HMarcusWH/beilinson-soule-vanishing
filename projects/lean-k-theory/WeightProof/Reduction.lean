module

public import WeightProof.IntegralMatrix
public import WeightProof.Grade
public import WeightProof.Smith
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Modular


/-!
Reducing a full-rank intertwiner. After Smith normal form the two
actions are triangular in opposite directions and their associated
graded actions are isomorphic.
-/

open Matrix

variable {m n : ℕ} {R S F : Type} [CommRing R] [CommRing S] [Field F]

def base (P : SquareGL ℤ m) (ρ : PolyRep n m) (X : Mat R n) : Mat R m :=
  (↑P⁻¹ : Mat ℤ m).map (Int.castRingHom R) * ρ.run X * P.val.map (Int.castRingHom R)

theorem base_natural (P : SquareGL ℤ m) (ρ : PolyRep n m) (φ : R →+* S) (X : Mat R n) :
    (base P ρ X).map φ = base P ρ (X.map φ) := by
  have hh (A : Mat ℤ m) :
      (A.map (Int.castRingHom R)).map φ = A.map (Int.castRingHom S) := by
    ext i j
    simp
  rw [base,base,Matrix.map_mul,Matrix.map_mul,hh,hh,ρ.natural]

theorem inv_int (P : SquareGL ℤ m) :
    (↑P⁻¹ : Mat ℤ m).map (Int.castRingHom R) * P.val.map (Int.castRingHom R) = 1 := by
  rw [← Matrix.map_mul,Units.inv_mul,Matrix.map_one] <;> simp

theorem int_inv (P : SquareGL ℤ m) :
    P.val.map (Int.castRingHom R) * (↑P⁻¹ : Mat ℤ m).map (Int.castRingHom R) = 1 := by
  rw [← Matrix.map_mul,Units.mul_inv,Matrix.map_one] <;> simp

theorem base_inter {B D : Mat ℤ m} {ρ σ : PolyRep n m}
    (hB : ∀ X : Mat ℤ n, B * ρ.run X = σ.run X * B)
    {P Q : SquareGL ℤ m} (h : B * P.val = Q.val * D) (X : Mat R n) :
    D.map (Int.castRingHom R) * base P ρ X = base Q σ X * D.map (Int.castRingHom R) := by
  let f := Int.castRingHom R
  have h' : (↑Q⁻¹ : Mat ℤ m) * B * P.val = D := by
    rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  have e : D.map f = (↑Q⁻¹ : Mat ℤ m).map f * B.map f * P.val.map f := by
    rw [← Matrix.map_mul,← Matrix.map_mul,h']
  have inv (T : SquareGL ℤ m) : T.val.map f * (↑T⁻¹ : Mat ℤ m).map f = 1 := int_inv T
  have hb : B.map f * ρ.run X = σ.run X * B.map f := universal hB X
  change D.map f * ((↑P⁻¹ : Mat ℤ m).map f * ρ.run X * P.val.map f) =
     (↑Q⁻¹ : Mat ℤ m).map f * σ.run X * Q.val.map f * D.map f
  rw [e]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (P.val.map f) ((↑P⁻¹ : Mat ℤ m).map f),inv,mul_one,
    Matrix.mul_assoc _ (Q.val.map f) ((↑Q⁻¹ : Mat ℤ m).map f),inv,mul_one,
    Matrix.mul_assoc _ (B.map f) (ρ.run X),hb,← Matrix.mul_assoc]

theorem base_entry {B : Mat ℤ m} {ρ σ : PolyRep n m} {p : ℕ}
    (hB : ∀ X : Mat ℤ n, B * ρ.run X = σ.run X * B)
    {P Q : SquareGL ℤ m} {v : Fin m → ℕ} {u : Fin m → ℤ}
    (h : B * P.val = Q.val * diagonal (fun i => (p:ℤ)^v i * u i))
    (X : Mat R n) (i j : Fin m) :
    (p:R)^v i * ((u i:R) * base P ρ X i j) =
    (p:R)^v j * ((u j:R) * base Q σ X i j) := by
  have e := base_inter hB h X
  have hd (w : Fin m → ℤ) :
      (diagonal w).map (Int.castRingHom R) = diagonal (fun i => (w i:R)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd] at e
  have he := congrArg (fun A : Mat R m => A i j) e
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Int.cast_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_pow,Int.cast_natCast,mul_comm (base Q σ X i j),mul_assoc,
    mul_assoc] at he
  exact he

theorem separate [IsDomain R] (p : ℕ) [NeZero p] [CharP F p] (hn : (p:R) ≠ 0)
    (φ : R →+* F) {a b : R} {i j : ℕ} (h : (p:R)^i*a=(p:R)^j*b) :
    (i < j → φ a = 0) ∧ (j < i → φ b = 0) ∧ (i = j → φ a = φ b) := by
  have aux {x y : R} {s t : ℕ} (he : (p:R)^s*x=(p:R)^t*y) (hlt : s < t) :
      φ x = 0 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [pow_succ,pow_add,mul_assoc,mul_assoc] at he
    rw [mul_left_cancel₀ (pow_ne_zero _ hn) he]
    simp [map_mul]
  exact ⟨aux h,aux h.symm,fun eq => congrArg φ
    (mul_left_cancel₀ (pow_ne_zero i hn) (by rwa [← eq] at h))⟩

open MvPolynomial in
theorem reduced {B : Mat ℤ m} {ρ σ : PolyRep n m} {p : ℕ} [NeZero p] [CharP F p]
    (hB : ∀ X : Mat ℤ n, B * ρ.run X = σ.run X * B)
    {P Q : SquareGL ℤ m} {v : Fin m → ℕ} {u : Fin m → ℤ}
    (h : B * P.val = Q.val * diagonal (fun i => (p:ℤ)^v i * u i))
    (hu : ∀ i, ¬ (p:ℤ) ∣ u i) (X : Mat F n) (i j : Fin m) :
    (v i < v j → base P ρ X i j = 0) ∧ (v j < v i → base Q σ X i j = 0) ∧
    (v i = v j → (u i:F) * base P ρ X i j = (u j:F) * base Q σ X i j) := by
  let Y : Mat (MvPolynomial (Fin n × Fin n) ℤ) n :=
    Matrix.of fun i j => MvPolynomial.X (i,j)
  let φ := eval₂Hom (Int.castRingHom F) (fun q : Fin n × Fin n => X q.1 q.2)
  have hY : Y.map φ = X := by ext; simp [Y,φ]
  have tr (T : SquareGL ℤ m) (τ : PolyRep n m) :
      φ (base T τ Y i j) = base T τ X i j := by
    have H := base_natural T τ φ Y
    rw [hY] at H
    exact congrArg (fun A : Mat F m => A i j) H
  have hp : (p:MvPolynomial (Fin n × Fin n) ℤ) ≠ 0 := by
    intro hp
    have hh := congrArg (eval (fun _ => (0:ℤ))) hp
    simp only [map_natCast,map_zero] at hh
    exact Nat.cast_ne_zero.mpr (NeZero.ne p) hh
  have he := separate p hp φ (base_entry hB h Y i j)
  simp only [map_mul,map_intCast,tr] at he
  have hn (l) : (u l:F) ≠ 0 := mt (CharP.intCast_eq_zero_iff F p _).mp (hu l)
  exact ⟨fun h => (mul_eq_zero.mp (he.1 h)).resolve_left (hn i),
    fun h => (mul_eq_zero.mp (he.2.1 h)).resolve_left (hn j),he.2.2⟩

end WeightProof.Modular
