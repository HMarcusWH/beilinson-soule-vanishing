import PolarWeight

/-!
Bilinearity on actual representations, by permutation of the standard bases.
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


variable {l k t : ℕ}

theorem perm_tens {f : G →* Single F n} {g : G →* Single F m} {u : G →* Single F k}
    {v : G →* Single F l} (h : Permuted f g) (e : Permuted u v) :
    Permuted (tens f u) (tens g v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := e
  refine ⟨finProdFinEquiv.symm.trans ((Equiv.prodCongr a b).trans finProdFinEquiv),?_⟩
  intro x i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  simp [tens_entry,ha,hb]

theorem perm_tens_swap (f : G →* Single F n) (g : G →* Single F m) :
    Permuted (tens f g) (tens g f) := by
  refine ⟨finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv),?_⟩
  intro a i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  simp [tens_entry,mul_comm]

theorem perm_tens_join (f : G →* Single F n) (g : G →* Single F m)
    (h : G →* Single F k) :
    Permuted (join (tens f h) (tens g h)) (tens (join f g) h) := by
  let e : Fin (n*k+m*k) ≃ Fin ((n+m)*k) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
      ((Equiv.sumProdDistrib (Fin n) (Fin m) (Fin k)).symm.trans
        ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))
  have ha (i : Fin n × Fin k) : e ((finProdFinEquiv i).castAdd (m*k)) =
      finProdFinEquiv (i.1.castAdd m,i.2) := by
    cases i
    simp [e,Equiv.sumProdDistrib,-Fin.natAdd_eq_addNat]
  have hb (i : Fin m × Fin k) : e ((finProdFinEquiv i).natAdd (n*k)) =
      finProdFinEquiv (i.1.natAdd n,i.2) := by
    cases i
    simp [e,Equiv.sumProdDistrib,-Fin.natAdd_eq_addNat]
  refine ⟨e,?_⟩
  intro x i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    rename_i i j <;> obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i <;>
    obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j <;>
    simp only [ha,hb,join_LL,join_LR,join_RL,join_RR,tens_entry,zero_mul]

def bil (x : Hom G d) (f : G →* Single F n) (g : G →* Single F m) :=
  symbol (tens f g) x

theorem bil_symm (x : Hom G d) (f : G →* Single F n) (g : G →* Single F m) :
    bil x f g = bil x g f := by rw [bil,bil,symbol_perm (perm_tens_swap f g)]

theorem bil_join (hd : 0 < d) (x : Hom G d) (f : G →* Single F n)
    (g : G →* Single F m) (h : G →* Single F k) :
    bil x (join f g) h = bil x f h + bil x g h := by
  rw [bil,← symbol_perm (perm_tens_join f g h),symbol_join hd]
  rfl

theorem bil_join_right (hd : 0 < d) (x : Hom G d) (f : G →* Single F n)
    (g : G →* Single F m) (h : G →* Single F k) :
    bil x f (join g h) = bil x f g + bil x f h := by
  rw [bil_symm,bil_join hd,bil_symm x g,bil_symm x h]

theorem bil_perm {f : G →* Single F n} {g : G →* Single F m} (x : Hom G d)
    (hp : Permuted f g) (h : G →* Single F k) :
    bil x f h = bil x g h := by rw [bil,bil,symbol_perm (perm_tens hp (perm_refl h))]

#print axioms perm_tens
#print axioms perm_tens_swap
#print axioms perm_tens_join
#print axioms bil_symm
#print axioms bil_join
#print axioms bil_join_right
#print axioms bil_perm

end WeightProof.Polar
