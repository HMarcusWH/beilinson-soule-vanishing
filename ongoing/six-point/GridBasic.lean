import WeightProof.Cyclic

/-!
Product chains before coinvariants. A cell consists of two nonempty
tuples. Bidegrees add. Bilinear extension is over the rationals throughout.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

namespace WeightProof.Grid

variable {G H I J P Q : Type} {d p q : ℕ}

abbrev Box (G H : Type) := (Slat G × Slat H) →₀ ℚ

def cell (s : Slat G) (t : Slat H) : Box G H := Finsupp.single (s,t) 1

def rect : Chain G →ₗ[ℚ] Chain H →ₗ[ℚ] Box G H :=
  Finsupp.linearCombination ℚ fun s => Finsupp.linearCombination ℚ (cell s)

theorem rect_one (s : Slat G) (t : Slat H) : rect (one s) (one t) = cell s t := by
  rw [rect,one,one,Finsupp.linearCombination_single,one_smul,Finsupp.linearCombination_single,
    one_smul]

def boxMap (f : Chain G →ₗ[ℚ] Chain I) (g : Chain H →ₗ[ℚ] Chain J) : Box G H →ₗ[ℚ] Box I J :=
  Finsupp.linearCombination ℚ fun a => rect (f (one a.1)) (g (one a.2))

theorem box_cell (f : Chain G →ₗ[ℚ] Chain I) (g : Chain H →ₗ[ℚ] Chain J)
    (s : Slat G) (t : Slat H) : boxMap f g (cell s t) = rect (f (one s)) (g (one t)) := by
  rw [boxMap,cell,Finsupp.linearCombination_single,one_smul]

theorem box_rect (f : Chain G →ₗ[ℚ] Chain I) (g : Chain H →ₗ[ℚ] Chain J)
    (x : Chain G) (y : Chain H) : boxMap f g (rect x y) = rect (f x) (g y) := by
  rw [expand x,expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,rect_one,box_cell]

theorem split_box (z : Box G H) :
    z = ∑ a ∈ z.support, z a • cell a.1 a.2 := by
  simpa [cell,Finsupp.smul_single,Finsupp.sum] using (Finsupp.sum_single z).symm

theorem box_eq {V : Type} [AddCommGroup V] [Module ℚ V] (f g : Box G H →ₗ[ℚ] V) (z : Box G H)
    (h : ∀ s t, f (cell s t) = g (cell s t)) : f z = g z := by
  rw [split_box z]
  simp only [map_sum,map_smul,h]

theorem box_comp (f : Chain I →ₗ[ℚ] Chain P) (g : Chain J →ₗ[ℚ] Chain Q)
    (a : Chain G →ₗ[ℚ] Chain I) (b : Chain H →ₗ[ℚ] Chain J) (z : Box G H) :
    boxMap f g (boxMap a b z) = boxMap (f.comp a) (g.comp b) z := by
  rw [split_box z]
  simp only [map_sum,map_smul,box_cell,box_rect,LinearMap.comp_apply]

theorem box_id (z : Box G H) : boxMap LinearMap.id LinearMap.id z = z := by
  rw [split_box z]
  simp only [map_sum,map_smul,box_cell,LinearMap.id_apply,rect_one]

def Total (G H : Type) (d : ℕ) : Submodule ℚ (Box G H) :=
  Finsupp.supported ℚ ℚ {a | a.1.len + a.2.len = d}

theorem cell_total {s : Slat G} {t : Slat H} (h : s.len+t.len = d) : cell s t ∈ Total G H d :=
  Finsupp.single_mem_supported _ _ h

theorem rect_total {x : Chain G} {y : Chain H} (hx : x ∈ Degree G p) (hy : y ∈ Degree H q) :
    rect x y ∈ Total G H (p+q) := by
  rw [expand x,expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  refine (Total ..).sum_mem fun s hs => (Total ..).smul_mem _ ?_
  refine (Total ..).sum_mem fun t ht => (Total ..).smul_mem _ ?_
  rw [rect_one]
  exact cell_total (congrArg₂ Nat.add ((Finsupp.mem_supported _ _).mp hx ht)
    ((Finsupp.mem_supported _ _).mp hy hs))

theorem by_total {V : Type} [AddCommGroup V] [Module ℚ V] {A : Submodule ℚ V}
    (f : Box G H →ₗ[ℚ] V) {z : Box G H} (hz : z ∈ Total G H d)
    (h : ∀ s t, s.len + t.len = d → f (cell s t) ∈ A) : f z ∈ A := by
  rw [split_box z,map_sum]
  exact A.sum_mem fun a ha => by
    rw [map_smul]
    exact A.smul_mem _ (h _ _ ((Finsupp.mem_supported _ _).mp hz ha))

theorem one_mem (s : Slat G) : one s ∈ Degree G s.len :=
  Finsupp.single_mem_supported _ _ rfl

theorem box_total {f : Chain G →ₗ[ℚ] Chain I} {g : Chain H →ₗ[ℚ] Chain J}
    (hf : ∀ s, f (one s) ∈ Degree I s.len) (hg : ∀ t, g (one t) ∈ Degree J t.len)
    {z : Box G H} (hz : z ∈ Total G H d) : boxMap f g z ∈ Total I J d :=
  by_total _ hz fun s t h => by rw [box_cell,← h];exact rect_total (hf _) (hg _)

#print axioms rect_one
#print axioms box_cell
#print axioms box_rect
#print axioms split_box
#print axioms box_eq
#print axioms box_comp
#print axioms box_id
#print axioms cell_total
#print axioms rect_total
#print axioms by_total
#print axioms one_mem
#print axioms box_total

end WeightProof.Grid
