import BasesSum

/-!
A commutative monoid on configurations of bases in a free module, functorial in the labels.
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


theorem row_exists (v : Panel F I) : ∃ (n : ℕ) (u : I → Single F n), row u = v := by
  obtain ⟨x,rfl⟩ := panel_exists v
  exact ⟨_,x.cols,rfl⟩

theorem row_trivial (n : ℕ) : row (fun _ : I => (1 : Single F n)) = 1 := by
  have he := row_pad (fun _ : I => (1 : Single F 0)) (Nat.zero_le n)
  simp only [Function.comp_def,map_one] at he
  exact he

theorem row_shift (u : I → Single F n) (a : Single F n) :
    row (fun i => u i * a) = row u := by
  exact row_related ⟨a⁻¹,fun i => ⟨1,Subgroup.one_mem _,by rw [mul_inv_cancel_right,one_mul]⟩⟩

theorem row_const (a : Single F n) : row (fun _ : I => a) = 1 := by
  have he := row_shift (fun _ : I => (1 : Single F n)) a
  simpa only [one_mul,row_trivial] using he

theorem panel_comm (x y : Panel F I) : x * y = y * x := by
  obtain ⟨n,a,rfl⟩ := row_exists x
  obtain ⟨m,b,rfl⟩ := row_exists y
  exact row_perm (perm_swap (MonoidHom.fst _ _) (MonoidHom.snd _ _)) (fun i => (a i,b i))

theorem panel_assoc (x y z : Panel F I) : x*y*z = x*(y*z) := by
  obtain ⟨n,a,rfl⟩ := row_exists x
  obtain ⟨m,b,rfl⟩ := row_exists y
  obtain ⟨k,c,rfl⟩ := row_exists z
  let G := Single F n × Single F m × Single F k
  let p : G →* Single F n := MonoidHom.fst _ _
  let q : G →* Single F m := (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
  let r : G →* Single F k := (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
  exact row_perm (perm_assoc p q r) (fun i => (a i,b i,c i))

theorem panel_unit (x : Panel F I) : x*1=x := by
  obtain ⟨n,a,rfl⟩ := row_exists x
  change row (block a (fun _ => (1 : Single F 0))) = row a
  have he : block a (fun _ => (1 : Single F 0)) = SquareGL.pad F (Nat.le_add_right n 0) ∘ a :=
    funext fun _ => (SquareGL.pad_add _ _).symm
  rw [he,row_pad]

instance : CommMonoid (Panel F I) where
  mul_comm := panel_comm
  mul_assoc := panel_assoc
  one_mul x := (panel_comm _ _).trans (panel_unit x)
  mul_one := panel_unit

def select (F : Type) [Field F] (u : I' → I) : Panel F I →* Panel F I' where
  toFun := Quotient.lift (fun x : Pack F I => row (x.cols ∘ u)) (by
    intro x y he
    obtain ⟨n,a,b,h⟩ := show Agrees x y from he
    exact showAt_iff.mpr ⟨n,a,b,related_comp h u⟩)
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨_,_,rfl⟩ := row_exists x
    obtain ⟨_,_,rfl⟩ := row_exists y
    rfl

theorem select_row (a : I → Single F n) (u : I' → I) : select F u (row a) = row (a ∘ u) := rfl

#print axioms row_exists
#print axioms row_trivial
#print axioms row_shift
#print axioms row_const
#print axioms panel_comm
#print axioms panel_assoc
#print axioms panel_unit
#print axioms select_row

end WeightProof.Bases
