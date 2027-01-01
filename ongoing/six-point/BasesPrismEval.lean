import BasesPrism

/-!
The averaged cocycle has exactly the same evaluation on every homogeneous cycle.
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


variable {S : Subgroup G} [Fintype S] {h g : List G → ℚ}

omit [Group G] in
theorem lin_faces (g : List G → ℚ) (hg : g [] = 0) (x : Chain G) :
    lin (faces g) x = lin g (raw x) := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lin_one,← atom_points s,atom_raw]
  have h : lin g (faces atom (points s)) = faces g (points s) :=
    (faces_map (lin g).toAddMonoidHom atom (points s)).trans
      (congrArg (fun u => faces u (points s)) (funext (lin_atom g hg)))
  rw [h]

omit [Group G] in
theorem lin_diff (g h : List G → ℚ) : lin (g-h) = lin g - lin h := by
  apply LinearMap.ext
  intro x
  rw [expand x]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun s _ => by
    rw [LinearMap.sub_apply,lin_one,lin_one,lin_one];rfl

theorem lin_mix (S : Subgroup G) [Fintype S] (hc : faces h = 0)
    (hi : ∀ a K, h (K.map (· * a)) = h K) (x : Chain G) (hx : bd x = 0) :
    lin (mix S h) x = lin h x := by
  have ht := lin_global (f := bridge S h) (fun a K => by rw [bridge_map,funext (hi a)])
  rw [← sub_eq_zero,← LinearMap.sub_apply,← lin_diff,← bridge_closed S hc,
    lin_faces _ rfl,← global_N ht,← bd_eq,hx,map_zero]

omit [Group G] in
theorem lin_pull {A : Type} (f : G → A) (h : List A → ℚ) (x : Chain G) :
    lin (fun K => h (K.map f)) x = lin h (send f x) := (lin_map f h x).symm

theorem value_cob {u : Maps (Disc F d)} (L : List (Port F G)) (x : Chain G) (hx : bd x = 0) :
    lin (value L (up F d u)) x = 0 := by
  have ht := lin_global (value_move L u)
  rw [value_step,lin_faces _ (value_empty _ _),← global_N ht,← bd_eq,hx,map_zero]

#print axioms lin_faces
#print axioms lin_diff
#print axioms lin_mix
#print axioms lin_pull
#print axioms value_cob

end WeightProof.Bases
