import SheetPrism

/-!
Reindexing the second sheet by left translation preserves all the right face identifications.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Copies

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases




open WeightProof.ConfigK

open WeightProof.Horn
variable {S : Type} [Group S] [Fintype S]


variable {a : Fin (d+2) → S} {t : Fin (d+2) → G} {x y : S → Fin (d+2) → G}

variable (l : Chain (G × G) →ₗ[ℚ] V) (hl : Boundary (G × G) (d+1) ≤ LinearMap.ker l)

def evalPair (v w : Fin (d+2) → G) : V :=
  l (Slat.N (liftSheet (fun i => (v i,w i))))

omit [Group S] in
theorem evaluate (x y z w : S → Fin (d+2) → G) :
    l (delta (glued x y) (glued z w)) =
      ∑ s, (evalPair l (x s) (y s) - evalPair l (z s) (w s)) := by
  simp only [delta,sheets,map_sum,map_sub,evalPair,Finset.sum_sub_distrib]
  rfl

include hl in
theorem equal_pairs {u v w z : S → Fin (d+2) → G}
    {r : Fin (d+2) → G} (h : Match a t x y) (h' : Match a t u v)
    (hw : Match a r w z) {w' z' : S → Fin (d+2) → G} (hw' : Match a r w' z') :
    ∑ s, (evalPair l (x s) (w s) - evalPair l (y s) (z s)) =
      ∑ s, (evalPair l (u s) (w' s) - evalPair l (v s) (z' s)) := by
  have he := hl (same_class (match_glued h hw) (match_glued h' hw'))
  rw [LinearMap.mem_ker,map_sub,evaluate,evaluate,sub_eq_zero] at he
  exact he

omit [Fintype S] in
theorem rotate (h : Match a t x y) (b : S) :
    Match a t (fun s => x (b*s)) (fun s => y (b*s)) :=
  fun i s j => by simpa only [mul_assoc] using h i (b*s) j

omit [Fintype S] in
theorem fixed_word (a : Fin (d+2) → S) (v : Fin (d+2) → G) :
    Match a (fun _ => 1) (fun _ => v) (fun _ => v) :=
  fun _ _ _ => (mul_one _).symm

#print axioms evaluate
#print axioms equal_pairs
#print axioms rotate
#print axioms fixed_word

end WeightProof.Copies
