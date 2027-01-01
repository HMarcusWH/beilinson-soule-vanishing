import RankSides
import RankReflection

/-!
Killing the diagonal subgroup annihilates the last obstruction. Use the extra mark to choose all the secondary vertices at once.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


variable {f : Form (Single F n)} {g : Row (Single F n) (Vec F n)}
  {v : Vec F n} {z : Chain (Single F n)}

theorem top_axes (hn : 0 < n) (ht : Ladder (arbitraryRows F n) f n 0 g)
    (hf : Kills (Torus.axis F n) n f)
    (hl : General (v :: axes F (List.finRange n))) (hz : z ∈ Degree (Single F n) 0) :
    faces g (v :: axes F (List.finRange n)) z = 0 := by
  let c (i : Fin n) := -v i
  have hc : ∀ i, c i ≠ 0 := fun i => neg_ne_zero.mpr (extra_nonzero hl i)
  have ha := List.nodup_finRange n
  have hK : ∀ K, corner (scaledPairs c (List.finRange n)) K →
      Full (arbitraryRows F n) (n+1) (v::K) := by
    intro K hk
    refine ⟨corner_general (L := [v]) hc hk hl,?_⟩
    simp [corner_length hk,scaledPairs]
  have hi := cube_top (fun _ hx _ hy => Torus.axis_comm hx hy) ht hf (sides hc ha)
    (fun K hk => sub_full (hK K hk) (List.Sublist.cons _ (List.Sublist.refl _)) rfl) v hz
  have he : variation (fun K => faces g (v::K) z) (scaledPairs c (List.finRange n)) =
      faces g (v::axes F (List.finRange n)) z := by
    rw [← primary c (List.finRange n)]
    apply variation_isolate
    intro K hk p hp hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    change c i • axis F i ∈ K at hy
    obtain ⟨I,J,rfl,h⟩ := corner_unique (i := i) ha hk hy (by
      simp [axis_entry,hc i])
    obtain ⟨a,hv,hy',hb⟩ := reflects v i (extra_nonzero hl i)
    refine top_swap hn ht _ _ I J (hK _ hk) a ?_ hz
    have hu : I.map (rowAct a) = I :=
      ((map_fixed_iff (rowAct a) id I).mpr (fun x hx =>
        hb x (h x (List.mem_append_left _ hx)))).trans (List.map_id _)
    have hw : J.map (rowAct a) = J :=
      ((map_fixed_iff (rowAct a) id J).mpr (fun x hx =>
        hb x (h x (List.mem_append_right _ hx)))).trans (List.map_id _)
    change (v::(I ++ (c i • axis F i)::J)).map (rowAct a) = _
    simp only [c,List.map_cons,List.map_append,hv,hy',hu,hw]
  exact he.symm.trans hi

theorem no_top (hn : 0 < n) (hf : Kills (Torus.axis F n) n f) :
    NoTop (arbitraryRows F n) n f := by
  intro g ht L hl z hz
  cases L with
  | nil => have := hl.2; simp at this
  | cons v L =>
    have hL : Full (arbitraryRows F n) n L :=
      sub_full hl (List.Sublist.cons _ (List.Sublist.refl _)) rfl
    have ha : Base (arbitraryRows F n) n (axes F (List.finRange n)) :=
      general_base le_rfl (by simpa using axes_base F (List.nodup_finRange n))
    obtain ⟨a,he⟩ := ha.2 L hL
    have h : move (arbitraryRows F n) a⁻¹ L = axes F (List.finRange n) := by
      rw [← he,← move_mul,mul_inv_cancel,move_one]
    rw [← top_move hn ht hl a⁻¹ hz]
    have hm := move_full _ hl a⁻¹
    have hh : move (arbitraryRows F n) a⁻¹ (v::L) =
        rowAct a⁻¹ v :: axes F (List.finRange n) := congrArg (List.cons _) h
    rw [hh] at hm ⊢
    exact top_axes hn ht hf hm.1 hz

#print axioms top_axes
#print axioms no_top

end WeightProof.Frame
