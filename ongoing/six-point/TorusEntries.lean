import TorusIndex

/-! Tensor square on diagonal matrices over an arbitrary field. -/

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

open Integral

def OnAxis (g : SquareGL F r) : Prop := ∀ i j, i ≠ j → g.val i j = 0

theorem axis_mul {g h : SquareGL F r} (hg : OnAxis g) (i j : Fin r) :
    (g*h).val i j = g.val i i * h.val i j := by
  change (g.val * h.val) i j = _
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro k _ hki
    rw [hg i k (Ne.symm hki),zero_mul]
  · simp

theorem axis_square {g : SquareGL F r} (hg : OnAxis g) : OnAxis (g*g) := by
  intro i j h
  rw [axis_mul hg,hg _ _ h,mul_zero]

theorem axis_tensor {g : SquareGL F r} (hg : OnAxis g) : OnAxis ((tensor r).gl F g) := by
  intro i j h
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  change (tensor r).run g.val _ _ = _
  rw [tensor_entry]
  by_cases a : i.1 = j.1
  · have b : i.2 ≠ j.2 := fun b => h (congrArg _ (Prod.ext a b))
    rw [hg _ _ b,mul_zero]
  · rw [hg _ _ a,zero_mul]

theorem axis_minor {g : SquareGL F r} (hg : OnAxis g) (i j : WedgeIndex r) :
    ((wedge r).gl F g).val (wedgeEquiv r i) (wedgeEquiv r j) =
      g.val i.val.1 j.val.1 * g.val i.val.2 j.val.2 := by
  change (wedge r).run g.val _ _ = _
  rw [wedge_entry]
  by_cases h : i.val.1 = j.val.2
  · have h' : i.val.2 ≠ j.val.1 := by
      have ht := i.prop
      rw [h] at ht
      exact (lt_trans j.prop ht).ne'
    rw [hg _ _ h', mul_zero,sub_zero]
  · rw [hg _ _ h,zero_mul,sub_zero]

theorem axis_wedge {g : SquareGL F r} (hg : OnAxis g) : OnAxis ((wedge r).gl F g) := by
  intro i j h
  obtain ⟨i,rfl⟩ := (wedgeEquiv r).surjective i
  obtain ⟨j,rfl⟩ := (wedgeEquiv r).surjective j
  rw [axis_minor hg]
  by_cases a : i.val.1 = j.val.1
  · have b : i.val.2 ≠ j.val.2 := fun b => h (congrArg _ (Subtype.ext (Prod.ext a b)))
    rw [hg _ _ b,mul_zero]
  · rw [hg _ _ a,zero_mul]

theorem axis_join {f : G →* SquareGL F n} {g : G →* SquareGL F m} {a : G}
    (hf : OnAxis (f a)) (hg : OnAxis (g a)) : OnAxis (join f g a) := by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rw [join_LL]
    exact hf _ _ (fun e => h (e ▸ rfl))
  · rw [join_LR]
  · rw [join_RL]
  · rw [join_RR]
    exact hg _ _ (fun e => h (e ▸ rfl))

def blocks (F : Type) [Field F] (r : ℕ) :
    SquareGL F r × SquareGL F r →* SquareGL F (width r) :=
  join (MonoidHom.fst _ _) ((join ((wedge r).gl F) ((wedge r).gl F)).comp (MonoidHom.snd _ _))

theorem axis_blocks {g : SquareGL F r} (hg : OnAxis g) : OnAxis (blocks F r (g*g,g)) := by
  apply axis_join
  · exact axis_square hg
  · exact axis_join (f := (wedge r).gl F) (g := (wedge r).gl F) (a := g)
      (axis_wedge hg) (axis_wedge hg)

theorem permutes {g : SquareGL F r} (hg : OnAxis g) (i j : Fin (width r)) :
    ((tensor r).gl F g).val (perm r i) (perm r j) = (blocks F r (g*g,g)).val i j := by
  by_cases h : i = j
  · subst j
    change (tensor r).run g.val _ _ = _
    unfold blocks
    cases i using Fin.addCases with
    | left i =>
      rw [perm_left,tensor_entry,join_LL]
      exact (axis_mul hg i i).symm
    | right i =>
      rw [join_RR]
      change _ = (join ((wedge r).gl F) ((wedge r).gl F) g).val _ _
      cases i using Fin.addCases with
      | left i =>
        obtain ⟨i,rfl⟩ := (wedgeEquiv r).surjective i
        rw [perm_upper,tensor_entry,join_LL,axis_minor hg]
      | right i =>
        obtain ⟨i,rfl⟩ := (wedgeEquiv r).surjective i
        rw [perm_lower,tensor_entry,join_RR,axis_minor hg,mul_comm]
        rfl
  · rw [axis_tensor hg _ _ ((perm r).injective.ne h),axis_blocks hg i j h]

#print axioms axis_mul
#print axioms axis_square
#print axioms axis_tensor
#print axioms axis_minor
#print axioms axis_wedge
#print axioms axis_join
#print axioms axis_blocks
#print axioms permutes

end WeightProof.Torus
