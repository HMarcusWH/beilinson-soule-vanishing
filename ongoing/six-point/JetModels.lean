import JetCofinal
import EdgeTests

/-!
Descend a determinant-one input to a finite type integral model, retaining the actual cycle and its support cost.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

namespace WeightProof.Jets

local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {d n m : ℕ}

open WeightProof.FieldTest Bounded

variable {F : Type} [Field F] {r : ℕ}

theorem model (x : Chain (special F r)) (hx : x ∈ Cycle _ d) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra.FiniteType ℤ S)
      (a : S →+* F), Function.Injective a ∧
      ∃ y ∈ Cycle (special S r) d, push (change a r) y = x ∧ y.support.card ≤ x.support.card := by
  let L := (labels x).image (special F r).subtype
  let T := matrixNames L
  let S := Algebra.adjoin ℤ (T : Set F)
  let a := S.toSubring.subtype
  let f := change a r
  have ha : Function.Injective a := Subtype.val_injective
  have hi : Function.Injective f := by
    intro g h e
    exact Subtype.ext ((section_retr S.toSubring _).injective (congrArg Subtype.val e))
  let g := Function.invFun f
  have hl : Function.LeftInverse g f := Function.leftInverse_invFun hi
  have g1 : g 1 = 1 := by rw [← map_one f]; exact hl 1
  have he : push f (send g x) = x := by
    change send f (send g x) = x
    rw [send_send]
    apply send_fixed
    intro b hb
    let u := retr S.toSubring r b.val
    have hu : SquareGL.map a r u = b.val :=
      entries_lift S.toSubring L (fun _ hw => Algebra.subset_adjoin hw)
        b.val (Finset.mem_image_of_mem _ hb)
    have hd : u ∈ special S r := by
      apply (mem_special u).mpr
      apply ha
      rw [← det_map,hu,(mem_special _).mp b.prop,map_one]
    obtain ⟨t,ht⟩ : ∃ t, f t = b := ⟨⟨u,hd⟩,Subtype.ext hu⟩
    exact Function.invFun_eq ⟨t,ht⟩
  have hd : send g x ∈ Cycle _ d := by
    refine ⟨send_graded g g1 hx.1,?_⟩
    change bd (send g x) = 0
    apply push_inj f g hl
    rw [← bd_push,he,map_zero]
    exact hx.2
  exact ⟨S, inferInstance,inferInstance,Algebra.FiniteType.adjoin_of_finite T.finite_toSet,
    a,ha,send g x,hd,he,(Finset.card_le_card
      (Finsupp.mapDomain_support (f := Slat.map g))).trans Finset.card_image_le⟩

#print axioms model

end WeightProof.Jets
