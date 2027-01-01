import BasesNormalize

/-!
A finite correction for any single closed normalized functional on basis configurations.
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


theorem row_solve (p : ℕ) {u : Maps (Disc F (d+1))} (hu : u ∈ Ribbon.Row _ p)
    (h : ∀ n (x : Slat.Cycle (Equipment F n p) (d+1)),
      lin (value (bundle F n p) u) x.val = 0) :
    ∃ b ∈ Ribbon.Row _ p, up F d b = u := by
  obtain ⟨b,hb,he⟩ := solve_finite p hu.1 h
  exact ⟨exclude b,⟨exclude_strict hb,exclude_clean b⟩,
    by rw [← exclude_up,he,exclude_fixed hu.2]⟩

theorem basis_mixed (F : Type) [Field F] : MixedZero (scheme F) := by
  intro d p u hp hu hc
  change up F (d+1) u = 0 at hc
  exact row_solve p (keep_isolate stretch_row hu _) fun n x =>
    tests_zero (by omega) hu hc _ (by rw [bundle_len];exact hp) x

theorem strict_form {x : Maps (Disc F (d+1))} (hx : x ∈ Ribbon.Row _ 1)
    (hc : δ _ (up F (d+1) x) = 0) :
    ∃ b ∈ Ribbon.Row _ 1, δ _ (route (stretch _) 1 (d+1) x - up F d b) = 0 :=
  strictify (basis_mixed F) (by decide : 0 < 1) hx hc

theorem single_additive {M : Type} [CommMonoid M] {x : Maps M} (h : δ M x = 0)
    (a b : M) : x [a*b] = x [a]+x [b] := by
  have he := congrFun h [a,b]
  change x [b] - (x [a*b] - x [a]) = (0:ℚ) at he
  exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he).symm)

theorem additive_square {M : Type} [CommMonoid M] {x : Maps M}
    (hx : x ∈ Ribbon.Row _ 1) (h : δ M x = 0) : stretch M x = (2:ℚ) • x := by
  ext L
  by_cases hl : L.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    change x [a*a] = (2:ℚ) • x [a]
    rw [single_additive h,two_smul]
  rw [(stretch_row x hx).1 L hl,Pi.smul_apply,hx.1 _ hl,smul_zero]

#print axioms row_solve
#print axioms basis_mixed
#print axioms strict_form
#print axioms single_additive
#print axioms additive_square

end WeightProof.Bases
