import SlotMobile

/-!
Trivial conjugation on the homology of the finite-rank subgroup and block doubling.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


variable {H : Type} [Group H] {u : H →* (Op F V)ˣ} {C : Op F V → Prop}
    {a b : Slot (Op F V)}

def move (t : RailGroup u C) (ha : Good a) := sendTo t.inj (rail_preserves t ha)

theorem move_place (t : RailGroup u C) (ha : Good a) : Places u a (move t ha) :=
  places_sendTo _ _

theorem move_comm (t : RailGroup u C) (ha : Good a) (hb : Good b) (h : Apart a b)
    (x y : H) : move t ha x * move t hb y = move t hb y * move t ha x := by
  apply t.inj
  rw [map_mul,map_mul,move_place t ha x,move_place t hb y,lift_apart h]

def double (t : RailGroup u C) := glue (move t (along_good evenLane))
  (move t (along_good oddLane)) (move_comm t _ _ lanes_apart)

theorem double_adds (t : RailGroup u C) : Adds (double t) :=
  on_glue _ t.inj (move_place t _) (move_place t _) lanes_apart
    (rail_near t (along_good evenLane)) (rail_near t (along_good oddLane)) (rail_admits t (good_times (along_good _) (along_good _))
      (good_times (along_good _) (along_good _)))

def rotate (g : Big F V) : Slot (Op F V) :=
  ⟨g.val.inv,g.val.val,g.val.val_inv⟩

theorem good_rotate (g : Big F V) : Good (rotate g) := by
  intro x hx
  have hv : Proper g.val.inv := wide_unit (g := g.val⁻¹) (wide_rev g.property)
  exact ⟨(hv _ hx).1,(wide_unit (g := g.val) g.property _ hx).2⟩

theorem quiet_collapse : Quiet (collapse F V) := by
  intro g d
  let t := rail_small (F := F) (V := V)
  let r := move t (good_rotate g)
  have he := move_place t (good_rotate g)
  refine ⟨r,?_,?_⟩
  · intro x
    apply Subtype.ext
    apply Units.ext
    change g.val.inv*x.val.val.val*g.val.val = (visible F V (r x)).val
    rw [show visible F V (r x) = _ from he x]
    change _ = 1+g.val.inv*(x.val.val.val-1)*g.val.val
    rw [mul_sub,mul_one,sub_mul,g.val.inv_val,add_sub_cancel]
  · have hh : Locally r (MonoidHom.id _) :=
      near_locally t.inj (rail_near t (good_rotate g)) he
        (fun x => (lift_same ((visible F V) x)).symm)
    rw [locally_fwd hh]
    exact LinearMap.ext (fun x => fwd_id x)

theorem move_ker (ha : Good a) (x : (collapse F V).ker) :
    move rail_blocks ha x.val = (move rail_small ha x).val := by
  apply Subtype.ext
  exact (move_place rail_blocks ha x.val).trans (move_place rail_small ha x).symm

#print axioms move_place
#print axioms move_comm
#print axioms double_adds
#print axioms good_rotate
#print axioms quiet_collapse
#print axioms move_ker

end WeightProof.Socket
