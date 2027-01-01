import PolarSpace

/-!
Coordinate equivalences for representations on full homology.
The conversion to conjugation follows Integral.value_equiv.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

open Matrix

variable {l k t : ℕ}

def Permuted (f : G →* Single F n) (g : G →* Single F m) :=
  ∃ e : Fin n ≃ Fin m, ∀ a i j, (g a).val (e i) (e j) = (f a).val i j

variable {f : G →* Single F n} {g : G →* Single F m} {h : G →* Single F k}
    {u : G →* Single F l}

theorem perm_refl (f : G →* Single F n) : Permuted f f := ⟨Equiv.refl _,fun _ _ _ => rfl⟩

theorem perm_symm (h : Permuted f g) : Permuted g f := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun a i j => ?_⟩
  rw [← he,e.apply_symm_apply,e.apply_symm_apply]

theorem perm_trans (h1 : Permuted f g) (h2 : Permuted g h) : Permuted f h := by
  obtain ⟨e,he⟩ := h1
  obtain ⟨v,hv⟩ := h2
  exact ⟨e.trans v,fun a i j => (hv a _ _).trans (he a i j)⟩

theorem perm_same {f g : G →* Single F n} (hp : f = g) : Permuted f g :=
  hp ▸ perm_refl f

theorem perm_conj {f g : G →* Single F n} (ht : Permuted f g) :
    ∃ b : Single F n, ∀ a, b * f a = g a * b := by
  obtain ⟨e,h⟩ := ht
  let P := (1 : Mat F n).submatrix e.symm id
  let Q := (1 : Mat F n).submatrix id e.symm
  have hpq : P * Q = 1 := by
    ext i j
    simp [P,Q,mul_apply,one_apply]
  have hqp : Q * P = 1 := by
    simp [Q,P,submatrix_mul_equiv]
  let b : SquareGL F n := ⟨P,Q,hpq,hqp⟩
  have hb (a) : b * f a = g a * b := by
    apply Units.ext
    change P * (f a).val = (g a).val * P
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    simp [P,mul_apply,one_apply,h,Equiv.symm_apply_eq]
  exact ⟨b,hb⟩

theorem perm_fwd {f g : G →* Single F n} (ht : Permuted f g) :
    fwd d f = fwd d g := by
  obtain ⟨b,hb⟩ := perm_conj ht
  exact fwd_conj _ _ b hb

def induced (f : G →* Single F n) : Hom G d →ₗ[ℚ] Space F d := (put n).comp (fwd d f)

theorem perm_induced (ht : Permuted f g) : induced (d := d) f = induced g := by
  have hh := Fintype.card_congr ht.choose
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  subst m
  rw [induced,induced,perm_fwd ht]

theorem perm_join (h1 : Permuted f g) (h2 : Permuted h u) :
    Permuted (join f h) (join g u) := by
  obtain ⟨e,he⟩ := h1
  obtain ⟨v,hv⟩ := h2
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr e v).trans finSumFinEquiv),?_⟩
  intro a i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [join_LL,join_LR,join_RL,join_RR,he,hv,-Fin.natAdd_eq_addNat]

theorem perm_swap (f : G →* Single F n) (g : G →* Single F m) :
    Permuted (join f g) (join g f) := by
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv),?_⟩
  intro a i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [join_LL,join_LR,join_RL,join_RR,-Fin.natAdd_eq_addNat]

theorem perm_assoc (f : G →* Single F n) (g : G →* Single F m) (h : G →* Single F k) :
    Permuted (join (join f g) h) (join f (join g h)) := by
  let e : Fin ((n+m)+k) ≃ Fin (n+(m+k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
        finSumFinEquiv)))
  have a (i : Fin n) : e ((i.castAdd m).castAdd k) = i.castAdd (m+k) := by
    simp [e,-Fin.natAdd_eq_addNat]
  have b (i : Fin m) : e ((i.natAdd n).castAdd k) = (i.castAdd k).natAdd n := by
    simp [e,-Fin.natAdd_eq_addNat]
  have c (i : Fin k) : e (i.natAdd (n+m)) = (i.natAdd m).natAdd n := by
    simp [e,-Fin.natAdd_eq_addNat]
  refine ⟨e,?_⟩
  intro x i j
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases <;>
      cases j using Fin.addCases with
      | left j => cases j using Fin.addCases <;> simp only [a,b,join_LL,join_LR,join_RL,join_RR]
      | right j => simp only [a,b,c,join_LR,join_RR]
  | right i =>
    cases j using Fin.addCases with
    | left j => cases j using Fin.addCases <;> simp only [a,b,c,join_RL,join_RR]
    | right j => simp only [c,join_RR]

theorem perm_middle (f : G →* Single F n) (g : G →* Single F m)
    (h : G →* Single F k) (u : G →* Single F l) :
    Permuted (join (join f g) (join h u)) (join (join f h) (join g u)) := by
  refine perm_trans (perm_assoc ..) (perm_trans ?_ (perm_symm (perm_assoc ..)))
  apply perm_join (perm_refl _)
  exact perm_trans (perm_symm (perm_assoc ..))
    (perm_trans (perm_join (perm_swap ..) (perm_refl _)) (perm_assoc ..))

#print axioms perm_refl
#print axioms perm_symm
#print axioms perm_trans
#print axioms perm_same
#print axioms perm_conj
#print axioms perm_fwd
#print axioms perm_induced
#print axioms perm_join
#print axioms perm_swap
#print axioms perm_assoc
#print axioms perm_middle

end WeightProof.Polar
