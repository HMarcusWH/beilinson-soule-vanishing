import CatalogueBand

/-!
The finite signed permutation group over a field of any characteristic.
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


def Mark (a : Single F n) :=
  ∀ i, ∃ j, ∃ c : F, (c = 1 ∨ c = -1) ∧ ∀ t, a.val i t = if j = t then c else 0

theorem marked_one (F : Type) [Field F] (n : ℕ) : Mark (1 : Single F n) :=
  fun i => ⟨i,1,Or.inl rfl,fun _ => one_apply⟩

theorem signed_product {a b : F} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp

theorem marked_mul {a b : Single F n} (ha : Mark a) (hb : Mark b) : Mark (a*b) := by
  intro i
  obtain ⟨j,c,hc,he⟩ := ha i
  obtain ⟨k,d,hd,hf⟩ := hb j
  refine ⟨k,c*d,signed_product hc hd,fun t => ?_⟩
  rw [Units.val_mul,Matrix.mul_apply]
  simp [he,ite_mul,hf,mul_ite]

def signs (F : Type) [Field F] (n : ℕ) : Subgroup (Single F n) where
  carrier := {a | Mark a ∧ Mark a⁻¹}
  one_mem' := ⟨marked_one F n,by rw [inv_one]; exact marked_one F n⟩
  mul_mem' {a b} ha hb :=
    ⟨marked_mul ha.1 hb.1,by rw [_root_.mul_inv_rev]; exact marked_mul hb.2 ha.2⟩
  inv_mem' {a} h := ⟨h.2,by rw [inv_inv]; exact h.1⟩

theorem signs_finite (F : Type) [Field F] (n : ℕ) : Finite (signs F n) := by
  let S : Set F := {0,1,-1}
  have hs : S.Finite := by simp [S]
  let : Fintype S := hs.fintype
  have he (a : signs F n) (i j : Fin n) : a.val.val i j ∈ S := by
    obtain ⟨k,c,hc,h⟩ := a.property.1 i
    rw [h]
    split <;> simp [S,hc]
  let code (a : signs F n) (i j : Fin n) : S := ⟨_,he a i j⟩
  refine Finite.of_injective code ?_
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun hab i) j)

instance signsFintype (F : Type) [Field F] (n : ℕ) : Fintype (signs F n) :=
  @Fintype.ofFinite _ (signs_finite F n)

#print axioms marked_one
#print axioms signed_product
#print axioms marked_mul
#print axioms signs_finite

end WeightProof.Bases
