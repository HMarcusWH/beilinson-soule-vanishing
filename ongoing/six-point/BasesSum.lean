import BasesSpace

/-!
Direct sum is independent of every padding and signed-basis choice.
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


open WeightProof.Integral

theorem row_perm {a : G →* Single F n} {b : G →* Single F m} (h : Permuted a b) (x : I → G) :
    row (a ∘ x) = row (b ∘ x) := by
  have he := Fintype.card_congr h.choose
  rw [Fintype.card_fin,Fintype.card_fin] at he
  subst m
  exact row_related (related_permute h x)

def block (a : I → Single F n) (b : I → Single F m) (i : I) :=
  SquareGL.block F n m (a i,b i)

theorem block_pad (a : I → Single F n) (b : I → Single F m) (u : n ≤ r) (v : m ≤ s) :
    row (block (SquareGL.pad F u ∘ a) (SquareGL.pad F v ∘ b)) = row (block a b) := by
  have he := row_perm (join_pad u v (MonoidHom.fst _ _) (MonoidHom.snd _ _))
    (fun i => (a i,b i))
  exact he.trans (row_pad (block a b) (Nat.add_le_add u v))

theorem block_related {a a' : I → Single F n} {b b' : I → Single F m}
    (h : Related (signs F n) a a') (g : Related (signs F m) b b') :
    Related (signs F (n+m)) (block a b) (block a' b') := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  refine ⟨SquareGL.block F n m (x,y),fun i => ?_⟩
  obtain ⟨t,ht,he⟩ := hx i
  obtain ⟨u,hu,hf⟩ := hy i
  refine ⟨_,signs_block ht hu,?_⟩
  unfold block
  rw [← map_mul,← map_mul,Prod.mk_mul_mk,Prod.mk_mul_mk,he,hf]

theorem block_agrees {x x' y y' : Pack F I} (h : Agrees x x') (g : Agrees y y') :
    row (block x.cols y.cols) = row (block x'.cols y'.cols) := by
  obtain ⟨r,hx,hx',he⟩ := h
  obtain ⟨s,hy,hy',hf⟩ := g
  exact (block_pad x.cols y.cols hx hy).symm.trans
    ((row_related (block_related he hf)).trans (block_pad x'.cols y'.cols hx' hy'))

instance : Mul (Panel F I) :=
  ⟨Quotient.lift₂ (fun x y : Pack F I => row (block x.cols y.cols))
    (fun _ _ _ _ h g => block_agrees h g)⟩

instance : One (Panel F I) := ⟨row (fun _ => (1 : Single F 0))⟩

theorem row_mul (a : I → Single F n) (b : I → Single F m) :
    row a * row b = row (block a b) := rfl

#print axioms row_perm
#print axioms block_pad
#print axioms block_related
#print axioms block_agrees
#print axioms row_mul

end WeightProof.Bases
