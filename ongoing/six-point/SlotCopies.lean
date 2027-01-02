import SlotJoin

/-!
Commuting placements induce the doubling and its homological compatibility.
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

variable {H : Type} [Group H] {u : H →* Rˣ} {a b : Slot R}

def Places (u : H →* Rˣ) (a : Slot R) (r : H →* H) :=
  ∀ x, u (r x) = lift a (u x)

def Preserves (u : H →* Rˣ) (a : Slot R) :=
  ∀ x, ∃ y, u y = lift a (u x)

def sendTo (hu : Function.Injective u) (ha : Preserves u a) : H →* H where
  toFun x := (ha x).choose
  map_one' := hu (by rw [(ha 1).choose_spec,map_one,map_one])
  map_mul' x y := hu (by rw [(ha (x*y)).choose_spec,map_mul u,map_mul,map_mul u,
    (ha x).choose_spec,(ha y).choose_spec])

theorem places_sendTo (hu : Function.Injective u) (ha : Preserves u a) :
    Places u a (sendTo hu ha) := fun x => (ha x).choose_spec

def glue (r s : H →* H) (h : ∀ x y, r x * s y = s y * r x) : H × H →* H where
  toFun x := r x.1 * s x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc, ← mul_assoc (r y.1),h,mul_assoc,mul_assoc]

theorem on_glue {r s : H →* H} (h : ∀ x y, r x * s y = s y * r x)
    (hu : Function.Injective u) (hr : Places u a r) (hs : Places u b s)
    (hab : Apart a b) (ha : Near u a (same R)) (hb : Near u b (same R))
    (hf : Admits u (times a b) (times b a)) :
    Adds (glue r s h) := by
  constructor
  · apply near_locally hu ha _ (fun x => (lift_same (u x)).symm)
    intro x
    change u (r x * s 1) = _
    rw [map_one,mul_one,hr x]
  · apply near_locally hu hb _ (fun x => (lift_same (u x)).symm)
    intro x
    change u (r 1 * s x) = _
    rw [map_one,one_mul,hs x]
  intro S
  obtain ⟨e,he,hS,hf'⟩ := hf (S.image Prod.fst ∪ S.image Prod.snd)
  obtain ⟨g,hg⟩ := hf' he (separate_of_apart e (apart_outer hab b a))
  refine ⟨g,fun x hx => hu ?_⟩
  have hx1 := hS x.1 (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hx)))
  have hx2 := hS x.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hx)))
  change u (g * (r (r x.1 * s x.2) * s (r x.1 * s x.2))) =
    u ((r (r x.1 * s x.1) * s (r x.2 * s x.2)) * g)
  have heq : ∀ w v, u (r w * s v) = lift a (u w) * lift b (u v) := by
    intro w v
    rw [map_mul,hr w,hs v]
  rw [map_mul u g,map_mul u _ g,hg,heq,heq,heq,heq,heq]
  exact swap_middle hab he _ _ hx1 hx2

#print axioms places_sendTo
#print axioms on_glue

end WeightProof.Socket
