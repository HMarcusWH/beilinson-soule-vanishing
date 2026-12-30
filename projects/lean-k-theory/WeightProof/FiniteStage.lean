module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Homology

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof

/-!
Simultaneous descent. A primitive certificate consists of a cycle
and one higher chain for its reduced diagonal. Both fit in the
same finitely generated subgroup.
-/

variable {G H : Type} {d : ℕ}

open scoped Classical

def entries : Slat G → Finset G
  | .tip a => {a}
  | .add a s => insert a (entries s)

def labels (x : Chain G) : Finset G :=
  x.support.biUnion entries

theorem map_fixed (f : G → G) (s : Slat G) (hf : ∀ a ∈ entries s, f a = a) :
    s.map f = s := by
  induction s with
  | tip a => rw [Slat.map, hf a (by simp [entries])]
  | add a s ih =>
    rw [Slat.map, hf a (by simp [entries]), ih (fun b hb => hf b (by simp [entries, hb]))]

theorem send_fixed (f : G → G) (x : Chain G) (hf : ∀ a ∈ labels x, f a = a) :
    send f x = x := by
  rw [expand x, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, send_one]
  exact congrArg (fun t => x s • one t)
    (map_fixed f s (fun a ha => hf a (Finset.mem_biUnion.mpr ⟨s, hs, ha⟩)))

variable [Group G] [Group H]

theorem send_graded (f : G → H) (h1 : f 1 = 1) {x : Chain G} (hx : x ∈ Graded G d) :
    send f x ∈ Graded H d :=
  by_support _ hx fun s hs => by
    rw [send_one]
    exact Finsupp.single_mem_supported _ _ ⟨(len_map ..).trans hs.1,
      by rw [head_map, hs.2, h1]⟩

theorem push_inj (f : H →* G) (r : G → H) (hr : Function.LeftInverse r f) :
    Function.Injective (push f) := by
  have inv (x : Chain H) : send r (push f x) = x := by
    change send r (send f x) = x
    rw [send_send, show (r ∘ f) = id from funext hr, send_id]
  exact Function.LeftInverse.injective (g := send r) inv

theorem descend (f : H →* G) (r : G → H) (hr : Function.LeftInverse r f)
    {x : Chain G} (hx : x ∈ Cycle G d) (fix : ∀ a ∈ labels x, f (r a) = a)
    {w : Chain (G × G)} (hw : w ∈ Graded (G × G) (d+1))
    (eq : bd w = push (diag G) x - push (MonoidHom.inl G G) x - push (MonoidHom.inr G G) x)
    (fix₂ : ∀ a ∈ labels w, f (r a.1) = a.1 ∧ f (r a.2) = a.2) :
    ∃ z ∈ Primitive H d, push f z = x := by
  let g := f.prodMap f
  let q : G × G → H × H := fun a => (r a.1, r a.2)
  have h1 : r 1 = 1 := by rw [← map_one f]; exact hr 1
  have zfix : push f (send r x) = x := by
    change send f (send r x) = x
    rw [send_send]
    exact send_fixed _ x fix
  have wfix : push g (send q w) = w := by
    change send g (send q w) = w
    rw [send_send]
    exact send_fixed _ w fun a ha => Prod.ext (fix₂ a ha).1 (fix₂ a ha).2
  refine ⟨send r x, mem_primitive.mpr ⟨⟨send_graded r h1 hx.1, ?_⟩,
    ⟨send q w, send_graded q (Prod.ext h1 h1) hw, ?_⟩⟩, zfix⟩
  · apply LinearMap.mem_ker.mpr
    apply push_inj f r hr
    rw [← bd_push, zfix, map_zero]
    exact hx.2
  · apply push_inj g q (fun a => Prod.ext (hr a.1) (hr a.2))
    have L : g.comp (MonoidHom.inl H H) = (MonoidHom.inl G G).comp f :=
      MonoidHom.ext fun _ => Prod.ext rfl (map_one f)
    have R : g.comp (MonoidHom.inr H H) = (MonoidHom.inr G G).comp f :=
      MonoidHom.ext fun _ => Prod.ext (map_one f) rfl
    have D : g.comp (diag H) = (diag G).comp f := rfl
    rw [← bd_push, wfix, eq, map_sub, map_sub, push_push, push_push, push_push,
      D, L, R, ← push_push, ← push_push, ← push_push, zfix]

theorem finite_stage (x : Prim G d) :
    ∃ (S : Finset G) (y : Prim (Subgroup.closure (S : Set G)) d),
      pfwd d (Subgroup.closure (S : Set G)).subtype y = x := by
  obtain ⟨z, rfl⟩ := pcl_surj d x
  obtain ⟨hz, w, hw, eq⟩ := mem_primitive.mp z.prop
  let S := labels z.val ∪ (labels w).image Prod.fst ∪ (labels w).image Prod.snd
  let U := Subgroup.closure (S : Set G)
  let r : G → U := fun a => if h : a ∈ U then ⟨a, h⟩ else 1
  have hr : Function.LeftInverse r U.subtype := by
    intro a
    change (if h : a.val ∈ U then (⟨a.val,h⟩ : U) else 1) = a
    rw [dite_eq_left a.prop]
  have fix (a : G) (ha : a ∈ S) : U.subtype (r a) = a := by
    have h : a ∈ U := Subgroup.subset_closure ha
    unfold r
    rw [dite_eq_left h]
    rfl
  have h1 (a : G) (ha : a ∈ labels z.val) : U.subtype (r a) = a :=
    fix a (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl ha))))
  have h2 (a : G × G) (ha : a ∈ labels w) :
      U.subtype (r a.1) = a.1 ∧ U.subtype (r a.2) = a.2 :=
    ⟨fix _ (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inr (Finset.mem_image_of_mem Prod.fst ha))))),
     fix _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem Prod.snd ha)))⟩
  obtain ⟨b, hb, e⟩ := descend U.subtype r hr hz h1 hw eq h2
  refine ⟨S, pcl d ⟨b,hb⟩, ?_⟩
  rw [pfwd_pcl]
  exact congrArg _ (Subtype.ext e)

end WeightProof
