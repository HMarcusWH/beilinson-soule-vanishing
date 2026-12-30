module

public import WeightProof.Reduction

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Modular


/-! Polynomial representations with equal rational characters induce
the same maps on rational group homology in all characteristics. -/

open Matrix

variable {F : Type} [Field F] {m n : ℕ}

def scaled (F : Type) [Field F] (u : Fin m → ℤ) (hu : ∀ i, (u i:F) ≠ 0) : SquareGL F m :=
  ⟨diagonal (fun i => (u i:F)),diagonal (fun i => (u i:F)⁻¹),
    by rw [diagonal_mul_diagonal]; simp [mul_inv_cancel₀,hu],
    by rw [diagonal_mul_diagonal]; simp [inv_mul_cancel₀,hu]⟩

def rescaled (F : Type) [Field F] (P : SquareGL ℤ m) (ρ : PolyRep n m) :
    SquareGL F n →* SquareGL F m :=
  let b := SquareGL.map (Int.castRingHom F) _ P
  (MulAut.conj b⁻¹).toMonoidHom.comp (ρ.gl F)

theorem rescaled_val (P : SquareGL ℤ m) (ρ : PolyRep n m) (x : SquareGL F n) :
    (rescaled F P ρ x).val = base P ρ x.val := by
  let b := SquareGL.map (Int.castRingHom F) _ P
  change (b⁻¹ * ρ.gl F x * (b⁻¹)⁻¹).val = _
  rw [inv_inv,Units.val_mul,Units.val_mul]
  have hi : b⁻¹ = SquareGL.map (Int.castRingHom F) _ P⁻¹ := (map_inv _ _).symm
  rw [hi]
  rfl

theorem rescaled_fwd (P : SquareGL ℤ m) (ρ : PolyRep n m) (d : ℕ) :
    fwd d (rescaled F P ρ) = fwd d (ρ.gl F) := by
  let b := SquareGL.map (Int.castRingHom F) _ P
  apply fwd_conj _ _ b
  intro x
  change b * (b⁻¹ * ρ.gl F x * (b⁻¹)⁻¹) = _
  rw [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

def rev (v : Fin m → ℕ) (i : Fin m) := Finset.univ.sup v - v i

theorem reverse_lt {v : Fin m → ℕ} {i j : Fin m} (h : rev v j < rev v i) :
    v i < v j := by
  unfold rev at h
  omega

theorem reverse_eq (v : Fin m → ℕ) (i j : Fin m) :
    rev v i = rev v j ↔ v i = v j := by
  have hi := Finset.le_sup (f:=v) (Finset.mem_univ i)
  have hj := Finset.le_sup (f:=v) (Finset.mem_univ j)
  unfold rev
  omega

theorem opposite {f g : SquareGL F n →* SquareGL F m} {v : Fin m → ℕ}
    (p : ℕ) [NeZero p] [CharP F p]
    (hf : Upper (rev v) f) (hg : Upper v g) (u : Fin m → ℤ)
    (hu : ∀ i, (u i:F) ≠ 0)
    (same : ∀ x i j, v i = v j → (u i:F)*(f x).val i j=(u j:F)*(g x).val i j)
    (d : ℕ) : fwd d f = fwd d g := by
  rw [← graded_homology p hf,← graded_homology p hg]
  apply fwd_conj _ _ (scaled F u hu)
  intro x
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  ext i j
  change (diagonal (fun i => (u i:F)) * (gradedRep hf x).val) i j =
      ((gradedRep hg x).val * diagonal (fun i => (u i:F))) i j
  rw [diagonal_mul,mul_diagonal,gradedRep_apply,gradedRep_apply]
  simp only [reverse_eq]
  by_cases e : v i = v j
  · rw [ite_eq_left e,ite_eq_left e,same _ _ _ e,mul_comm]
  · simp [e]

theorem fwd_prime (p : ℕ) [NeZero p] [CharP F p] (hp : p ≠ 1)
    {ρ σ : PolyRep n m} (e : ρ.char = σ.char) (d : ℕ) :
    fwd d (ρ.gl F) = fwd d (σ.gl F) := by
  obtain ⟨B,hB,h⟩ := integer_intertwiner e
  obtain ⟨P,Q,v,u,hu,hs⟩ := smith_prime B hB hp
  rw [← rescaled_fwd P,← rescaled_fwd Q σ]
  have ha : Upper (rev v) (rescaled F P ρ) := by
    intro x i j hj
    rw [rescaled_val]
    exact (reduced h hs hu x.val i j).1 (reverse_lt hj)
  have hb : Upper v (rescaled F Q σ) := by
    intro x i j hj
    rw [rescaled_val]
    exact (reduced h hs hu x.val i j).2.1 hj
  refine opposite p ha hb u (fun i => mt (CharP.intCast_eq_zero_iff F p _).mp (hu i)) ?_ d
  intro x i j
  rw [rescaled_val,rescaled_val]
  exact (reduced h hs hu x.val i j).2.2

theorem fwd_char {ρ σ : PolyRep n m} (e : ρ.char = σ.char) (d : ℕ) :
    fwd d (ρ.gl F) = fwd d (σ.gl F) := by
  rcases CharP.exists F with ⟨p,hp⟩
  have : CharP F p := hp
  by_cases h : p = 0
  · subst p
    have : CharZero F := CharP.charP_to_charZero F
    obtain ⟨b,hb⟩ := PolyRep.conjugate F e
    exact fwd_conj _ _ b hb
  · have : NeZero p := ⟨h⟩
    exact fwd_prime p (CharP.char_ne_one F p) e d

end WeightProof.Modular
