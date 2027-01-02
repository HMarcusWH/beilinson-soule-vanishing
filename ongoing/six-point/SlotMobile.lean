import SlotLane

/-!
The same finite swaps work in the extension and in its kernel.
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

structure RailGroup (u : H →* (Op F V)ˣ) (C : Op F V → Prop) : Prop where
  inj : Function.Injective u
  localOp : Local C
  bound : ∀ {x}, C x → Wide x
  move : ∀ {f}, Good f → ∀ {x}, C x → C (f.i*x) ∧ C (x*f.p)
  uniform : ∀ x, C ((u x).val-1)
  realize : ∀ g : (Op F V)ˣ, C (g.val-1) → ∃ x, u x = g

def visible (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  (blocks F V).subtype.comp (collapse F V).ker.subtype

theorem rail_blocks : RailGroup (blocks F V).subtype Wide where
  inj := Subtype.val_injective
  localOp := wide_local
  bound := fun h => h
  move := fun {_} h {_} hh => h _ hh
  uniform := fun x => x.property
  realize := fun g h => ⟨⟨g,h⟩,rfl⟩

theorem in_ker {x : Big F V} : x ∈ (collapse F V).ker ↔ Tiny (x.val.val-1) := by
  rw [collapse_kernel]
  rfl

theorem rail_small : RailGroup (visible F V) Tight where
  inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  localOp := tight_local
  bound := fun h => h.1
  move := fun {_} h {_} hh => ⟨⟨(h _ hh.1).1,mul_tiny _ hh.2⟩,⟨(h _ hh.1).2,tiny_mul hh.2 _⟩⟩
  uniform := fun x => ⟨x.val.property,in_ker.mp x.property⟩
  realize := fun g h => ⟨⟨⟨g,h.1⟩,in_ker.mpr h.2⟩,rfl⟩

theorem has_seats (t : RailGroup u C) (S : Finset H) :
    ∃ e, C e ∧ e*e=e ∧ Seats u e S := by
  let v : H → Op F V := fun x => (u x).val-1
  have hh : ∀ y ∈ S.image v, C y := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact t.uniform x
  obtain ⟨e,he,hf,hg⟩ := meet_all t.localOp _ hh
  exact ⟨e,he,hf,fun x hx => hg _ (Finset.mem_image_of_mem v hx)⟩

theorem permits (t : RailGroup u C) (ha : Good a) (hb : Good b) {e} (ce : C e) :
    Allows u e a b := by
  intro he h
  apply t.realize
  change C (flipOn e a b - 1)
  rw [flipOn,add_sub_cancel_left,sub_mul,mul_sub]
  have c := t.localOp.sub (t.move hb ce).1 (t.move ha ce).1
  exact t.localOp.sub (t.move ha c).2 (t.move hb c).2

theorem rail_admits (t : RailGroup u C) (ha : Good a) (hb : Good b) :
    Admits u a b := by
  intro S
  obtain ⟨e,ce,he,hs⟩ := has_seats t S
  exact ⟨e,he,hs,permits t ha hb ce⟩

theorem rail_near (t : RailGroup u C) (ha : Good a) : Near u a (same (Op F V)) := by
  intro S
  obtain ⟨e,ce,he,hs⟩ := has_seats t S
  have we := t.bound ce
  obtain ⟨n,h1,h2⟩ := common (ha _ we).1 (ha _ we).2
  obtain ⟨m,hm⟩ := we
  let k := max n m
  have hl := holds_trans (cut_le (F := F) (V := V) (le_max_left n m)) h1
  have hr := holds_trans (cut_le (F := F) (V := V) (le_max_left n m)) h2
  have hc := holds_trans (cut_le (F := F) (V := V) (le_max_right n m)) hm
  let s := along F V (spare k)
  have hz : cut F V k * s.i = 0 ∧ s.p * cut F V k = 0 := spare_off k
  have hi {x : Op F V} (hx : Holds (cut F V k) x) : s.p*x=0 := by
    calc
      _ = s.p*(cut F V k*x) := by rw [hx.1]
      _ = _ := by rw [← mul_assoc,hz.2,zero_mul]
  have hp {x : Op F V} (hx : Holds (cut F V k) x) : x*s.i=0 := by
    calc
      _ = x*cut F V k*s.i := by rw [hx.2]
      _ = _ := by rw [mul_assoc,hz.1,mul_zero]
  refine ⟨e,he,hs,s,⟨?_,?_⟩,⟨?_,?_⟩,permits t ha (along_good _) ce,
    permits t (along_good _) good_same ce⟩
  · rw [← mul_assoc e,hp hr,zero_mul]
  · rw [mul_assoc,mul_assoc,hi hl,mul_zero]
  · change e*(s.p*1)*e=_
    rw [mul_one,mul_assoc,hi hc,mul_zero]
  · change e*(1*s.i)*e=_
    rw [one_mul,hp hc,zero_mul]

theorem rail_preserves (t : RailGroup u C) (ha : Good a) : Preserves u a := by
  intro x
  apply t.realize
  rw [lift_val]
  exact (t.move ha (t.move ha (t.uniform x)).1).2

#print axioms rail_blocks
#print axioms in_ker
#print axioms rail_small
#print axioms has_seats
#print axioms permits
#print axioms rail_admits
#print axioms rail_near
#print axioms rail_preserves

end WeightProof.Socket
