import BasesDelete

/-!
The normalized two differentials on signed-basis configurations.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


theorem unique_disc (x : Disc F 0) : x = 1 := by
  obtain ⟨n,f,rfl⟩ := row_exists x
  have he : f = fun _ => f 0 := funext fun _ => congrArg f (Fin.ext (by omega))
  rw [he,row_const]

theorem row_ground (p : ℕ) (u : Maps (Disc F 0)) (h : u ∈ Ribbon.Row _ (p+1)) :
    u = 0 := by
  ext L
  cases L with
  | nil => exact h.1 _ (by simp)
  | cons a L => exact h.2 _ (List.mem_cons.mpr (.inl (unique_disc a).symm))

theorem up_preserve (u : Maps (Disc F d)) (h : u ∈ Ribbon.Row _ p) :
    up F d u ∈ Ribbon.Row _ p := by
  rw [up,LinearMap.sum_apply]
  exact (Ribbon.Row _ _).sum_mem fun i _ =>
    (Ribbon.Row _ _).smul_mem _ (draw_row (select F i.succAbove) h)

theorem up_commute (u : Maps (Disc F d)) :
    δ _ (up F d u) = up F d (δ _ u) := by
  simp only [up,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,delta_draw]

theorem up_equiv (u : Maps (Disc F d)) :
    stretch _ (up F d u) = up F d (stretch _ u) := by
  simp only [up,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,stretch_draw]

def scheme (F : Type) [Field F] : Ribbon.System (Disc F) where
  up := up F
  square _ := up_up
  preserve _ _ := up_preserve
  commute _ := up_commute
  equiv _ := up_equiv
  ground := row_ground

theorem value_empty (L : List (Port F G)) (u : Maps (Disc F d)) : value L u [] = 0 := by
  simp [value]

theorem value_closed (L : List (Port F G)) {u : Maps (Disc F d)} (h : up F d u = 0) :
    faces (value L u) = 0 := by
  rw [← value_step,h]
  ext K
  simp [value]

theorem display_move (L : List (Port F G)) {K : List G} (h : K.length = d+1) (a : G) :
    display d L (K.map (· * a)) = display d L K := by
  have he : atFin d (K.map (· * a)) = fun i => atFin d K i * a := by
    ext i
    simp [atFin,List.getElem?_map,List.getElem?_eq_getElem (show i.val < K.length from h.symm ▸ i.isLt)]
  apply congrArg (fun f => L.map f)
  ext b
  rw [expose,expose,he]
  simp only [Function.comp_def,map_mul]
  exact row_shift _ _

theorem value_move (L : List (Port F G)) (u : Maps (Disc F d)) (a : G) (K : List G) :
    value L u (K.map (· * a)) = value L u K := by
  rw [value,value,List.length_map]
  split
  · rw [display_move _ ‹_›]
  rfl

#print axioms unique_disc
#print axioms row_ground
#print axioms up_preserve
#print axioms up_commute
#print axioms up_equiv
#print axioms value_empty
#print axioms value_closed
#print axioms display_move
#print axioms value_move

end WeightProof.Bases
