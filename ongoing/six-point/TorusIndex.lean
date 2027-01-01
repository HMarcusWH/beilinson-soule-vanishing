import Tensor

/-! Splitting ordered pairs into the diagonal and two ordered copies of
the unordered pairs. -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable

namespace WeightProof.Torus

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

def unpack (n : ℕ) : Fin n ⊕ WedgeIndex n ⊕ WedgeIndex n → Fin n × Fin n :=
  Sum.elim (fun i => (i,i)) (Sum.elim (fun i => i.val) (fun i => i.val.swap))

theorem unpack_bij (n : ℕ) : Function.Bijective (unpack n) := by
  constructor
  · rintro (i|i|i) (j|j|j) e
    · exact congrArg Sum.inl (congrArg Prod.fst e)
    · change (i,i) = j.val at e
      have h := j.prop
      rw [← e] at h
      exact False.elim (lt_irrefl _ h)
    · change (i,i) = j.val.swap at e
      have h : j.val.swap.2 < j.val.swap.1 := j.prop
      rw [← e] at h
      exact False.elim (lt_irrefl _ h)
    · change i.val = (j,j) at e
      have h := i.prop
      rw [e] at h
      exact False.elim (lt_irrefl _ h)
    · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext e))
    · change i.val = j.val.swap at e
      have h := i.prop
      rw [e] at h
      exact False.elim (lt_asymm j.prop h)
    · change i.val.swap = (j,j) at e
      have h : i.val.swap.2 < i.val.swap.1 := i.prop
      rw [e] at h
      exact False.elim (lt_irrefl _ h)
    · change i.val.swap = j.val at e
      have h : i.val.swap.2 < i.val.swap.1 := i.prop
      rw [e] at h
      exact False.elim (lt_asymm j.prop h)
    · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (congrArg Prod.swap e)))
  · rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · exact ⟨.inr (.inl ⟨(i,j),h⟩),rfl⟩
    · subst j
      exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (.inr ⟨(j,i),h⟩),rfl⟩

abbrev width (n : ℕ) := n + (wedgeRank n + wedgeRank n)

def perm (n : ℕ) : Fin (width n) ≃ Fin (n*n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (wedgeEquiv n).symm (wedgeEquiv n).symm))).trans
      ((Equiv.ofBijective (unpack n) (unpack_bij n)).trans finProdFinEquiv))

theorem perm_left (i : Fin n) :
    perm n (i.castAdd (wedgeRank n + wedgeRank n)) = finProdFinEquiv (i,i) := by
  simp [perm,unpack,-Fin.natAdd_eq_addNat]

theorem perm_upper (i : WedgeIndex n) :
    perm n (((wedgeEquiv n i).castAdd (wedgeRank n)).natAdd n) = finProdFinEquiv i.val := by
  simp [perm,unpack,-Fin.natAdd_eq_addNat]

theorem perm_lower (i : WedgeIndex n) :
    perm n (((wedgeEquiv n i).natAdd (wedgeRank n)).natAdd n) = finProdFinEquiv i.val.swap := by
  simp [perm,unpack,-Fin.natAdd_eq_addNat]

#print axioms unpack_bij
#print axioms perm_left
#print axioms perm_upper
#print axioms perm_lower

end WeightProof.Torus
