import PoleDetect

/-!
For two primitive factors the mixed diagonals vanish when the first marginal vanishes.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pole

open WeightProof.Socket WeightProof.Pass
variable {F : Type} [Field F]


open WeightProof.Grid WeightProof.Polar WeightProof.Integral Stable

variable {G H L : Type} [Group G] [Group H] [Group L] {p q d m : ℕ}


theorem prim_sum (x : Prim G p) :
    fwd p (diag G) x.val =
      fwd p (MonoidHom.inl G G) x.val + fwd p (MonoidHom.inr G G) x.val := by
  have he := mem_prim.mp x.prop
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact he)

theorem prim_first (x : Hom G 1) : x ∈ Prim G 1 :=
  mem_prim.mpr (mixed_span (MonoidHom.id G) (MonoidHom.id G) (by decide : 0 < 1)
    ⊥ (fun p q e hp hq _ _ => by omega) x)

def squares (f : G × H →* L) : (G × G) × (H × H) →* L × L where
  toFun t := (f (t.1.1,t.2.1),f (t.1.2,t.2.2))
  map_one' := by change (f 1,f 1) = _; simp
  map_mul' x y := by
    change (f ((x.1.1,x.2.1)*(y.1.1,y.2.1)),f ((x.1.2,x.2.2)*(y.1.2,y.2.2))) = _
    rw [map_mul,map_mul]
    rfl

theorem primitive_cross (e : p+q=d) (f : G × H →* L) (x : Prim G p) (y : Prim H q)
    (hx : fwd p (f.comp (MonoidHom.inl G H)) x.val = 0) :
    fwd d f (cross e x.val y.val) ∈ Prim L d := by
  let a := f.comp (MonoidHom.inl G H)
  let b := f.comp (MonoidHom.inr G H)
  have he : fwd d (a.prodMap b) (cross e x.val y.val) = 0 := by
    rw [cross_fwd,show fwd p a x.val = 0 from hx,map_zero,LinearMap.zero_apply]
  have hk : fwd d ((MulEquiv.prodComm : L × L ≃* L × L).toMonoidHom.comp (a.prodMap b))
      (cross e x.val y.val) = 0 := by
    rw [← fwd_fwd,he,map_zero]
  have hh : (diag L).comp f = (squares f).comp ((diag G).prodMap (diag H)) := rfl
  have hl : (squares f).comp ((MonoidHom.inl G G).prodMap (MonoidHom.inl H H)) =
      (MonoidHom.inl L L).comp f := by
    apply MonoidHom.ext
    intro w
    change (f w, f 1) = (f w,1)
    rw [map_one]
  have hr : (squares f).comp ((MonoidHom.inr G G).prodMap (MonoidHom.inr H H)) =
      (MonoidHom.inr L L).comp f := by
    apply MonoidHom.ext
    intro w
    change (f 1, f w) = (1,f w)
    rw [map_one]
  have hab : (squares f).comp ((MonoidHom.inl G G).prodMap (MonoidHom.inr H H)) =
      a.prodMap b := rfl
  have hba : (squares f).comp ((MonoidHom.inr G G).prodMap (MonoidHom.inl H H)) =
      (MulEquiv.prodComm : L × L ≃* L × L).toMonoidHom.comp (a.prodMap b) := rfl
  rw [mem_prim,fwd_fwd,fwd_fwd,fwd_fwd,hh,← fwd_fwd,cross_fwd,prim_sum,prim_sum]
  simp only [map_add,LinearMap.add_apply,← cross_fwd,fwd_fwd,hl,hr,hab,hba,he,hk]
  abel

#print axioms prim_sum
#print axioms prim_first
#print axioms primitive_cross

end WeightProof.Pole
