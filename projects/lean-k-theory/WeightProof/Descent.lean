module

public import WeightProof.Change

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Bounded

/-!
Finite support of a class in one Adams eigenspace. The tuple,
its reduced diagonal boundary and its padded eigenvalue boundary
can all be transported along a single inclusion of fields.
-/

open Certificates Change
open scoped Classical

section

variable {F : Type} [CommRing F] {n d q : ℕ}

def matrixNames (U : Finset (SquareGL F n)) : Finset F :=
  (Finset.univ : Finset (↥U × Bool × Fin n × Fin n)).image fun v =>
      (if v.2.1 then v.1.val else v.1.val⁻¹).val v.2.2.1 v.2.2.2

variable (E : Subring F)

theorem incl_injective (n : ℕ) : Function.Injective (SquareGL.map E.subtype n) := by
  intro u v h
  apply Units.ext
  ext i j
  exact congrArg (fun z : SquareGL F n => z.val i j) h

noncomputable def retr (n : ℕ) : SquareGL F n → SquareGL E n :=
  Function.invFun (SquareGL.map E.subtype n)

theorem section_retr (n : ℕ) :
    Function.LeftInverse (retr E n) (SquareGL.map E.subtype n) :=
  Function.leftInverse_invFun (incl_injective E n)

theorem entries_lift (U : Finset (SquareGL F n))
    (h : ∀ a ∈ matrixNames U, a ∈ E) (x : SquareGL F n) (hx : x ∈ U) :
    SquareGL.map E.subtype n (retr E n x) = x := by
  let a : Mat E n := Matrix.of fun i j =>
    ⟨x.val i j,h _ (Finset.mem_image.mpr ⟨(⟨x,hx⟩,true,i,j),Finset.mem_univ _,rfl⟩)⟩
  let b : Mat E n := Matrix.of fun i j =>
    ⟨(x⁻¹).val i j,h _ (Finset.mem_image.mpr ⟨(⟨x,hx⟩,false,i,j),Finset.mem_univ _,rfl⟩)⟩
  have inj : Function.Injective (E.subtype.mapMatrix (m := Fin n)) := by
    intro A B h
    ext i j
    exact congrArg (fun m : Mat F n => m i j) h
  have va : E.subtype.mapMatrix a = x.val := rfl
  have vb : E.subtype.mapMatrix b = x.inv := rfl
  have h1 : a * b = 1 := inj (by rw [map_mul,map_one,va,vb,x.val_inv])
  have h2 : b * a = 1 := inj (by rw [map_mul,map_one,va,vb,x.inv_val])
  let y : SquareGL E n := ⟨a,b,h1,h2⟩
  have e : SquareGL.map E.subtype n y = x := Units.ext rfl
  rw [← e, section_retr E n y]

def cycleNames (x : Chain (SquareGL F n)) (w : Chain (SquareGL F n × SquareGL F n)) :=
  labels x ∪ (labels w).image Prod.fst ∪ (labels w).image Prod.snd

theorem primitive_lift (x : Primitive (SquareGL F n) d) :
    ∃ T : Finset F, ∀ E : Subring F, (∀ a ∈ T, a ∈ E) →
      ∃ z : Primitive (SquareGL E n) d, onCycles E.subtype d n z = x := by
  obtain ⟨hx,w,hw,e⟩ := mem_primitive.mp x.prop
  let U := cycleNames x.val w
  refine ⟨matrixNames U,fun E h => ?_⟩
  have fx := entries_lift E U h
  have f1 (g) (hg : g ∈ labels x.val) : SquareGL.map E.subtype n (retr E n g) = g :=
    fx g (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hg))))
  have f2 (g : SquareGL F n × SquareGL F n) (hg : g ∈ labels w) :
      SquareGL.map E.subtype n (retr E n g.1) = g.1 ∧
      SquareGL.map E.subtype n (retr E n g.2) = g.2 :=
    ⟨fx _ (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inr (Finset.mem_image_of_mem Prod.fst hg))))),
     fx _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem Prod.snd hg)))⟩
  obtain ⟨z,hz,hp⟩ := descend _ _ (section_retr E n) hx f1 hw e f2
  exact ⟨⟨z,hz⟩,Subtype.ext hp⟩

theorem padded_lift (x : Primitive (SquareGL F n) d)
    (hx : FitsAfterPadding (PolyRep.operations F) x) :
    ∃ T : Finset F, ∀ E : Subring F, (∀ a ∈ T, a ∈ E) →
      ∀ z : Primitive (SquareGL E n) d, onCycles E.subtype d n z = x →
        FitsAfterPadding (PolyRep.operations E) z := by
  obtain ⟨m,h,w,hw,e⟩ := hx
  refine ⟨matrixNames (labels w),fun E hT z hz => ?_⟩
  let f := SquareGL.map E.subtype m
  let r := retr E m
  have hr : Function.LeftInverse r f := section_retr E m
  have h1 : r 1 = 1 := by rw [← map_one f]; exact hr 1
  have fix : push f (send r w) = w := by
    change send f (send r w) = w
    rw [send_send]
    exact send_fixed _ w (entries_lift E (labels w) hT)
  refine ⟨m,h,send r w,send_graded _ h1 hw,?_⟩
  apply push_inj f r hr
  rw [← bd_push,fix,e,← hz]
  exact (congrArg Subtype.val (on_enlarge E.subtype h z)).symm

theorem simultaneous (x : Primitive (SquareGL F n) d)
    (hx : FitsAfterPadding (PolyRep.operations F) (defect (PolyRep.operations F) q x)) :
    ∃ T : Finset F, ∀ E : Subring F, (∀ a ∈ T, a ∈ E) →
      ∃ z : Primitive (SquareGL E n) d, onCycles E.subtype d n z = x ∧
        FitsAfterPadding (PolyRep.operations E) (defect (PolyRep.operations E) q z) := by
  obtain ⟨A,hA⟩ := primitive_lift x
  obtain ⟨B,hB⟩ := padded_lift _ hx
  refine ⟨A ∪ B, fun E h => ?_⟩
  obtain ⟨z,hz⟩ := hA E (fun a ha => h a (Finset.mem_union.mpr (.inl ha)))
  refine ⟨z,hz,hB E (fun a ha => h a (Finset.mem_union.mpr (.inr ha))) _ ?_⟩
  rw [on_defect,hz]

end

variable {F : Type} [Field F] {d q : ℕ}

theorem local_to_global (h : ∀ T : Finset F, ∃ E : Subfield F,
    (∀ a ∈ T, a ∈ E) ∧ Vanishes E q d) : Vanishes F q d := by
  rw [← certificate_iff F q d d]
  intro n hn x hx
  obtain ⟨T,ht⟩ := simultaneous x hx
  obtain ⟨E,hE,he⟩ := h T
  obtain ⟨z,rfl,hz⟩ := ht E.toSubring hE
  exact fits E.subtype z ((certificate_iff E q d d).mpr he n hn z hz)

def Generated (L : Type) [Field L] : Prop :=
  ∃ A : Finset L, Subfield.closure (A : Set L) = ⊤

theorem generated_closure (T : Finset F) : Generated (Subfield.closure (T : Set F)) := by
  let L := Subfield.closure (T : Set F)
  let a : ↥T → L := fun i => ⟨i.val,Subfield.subset_closure i.prop⟩
  let U := Finset.univ.image a
  let H := Subfield.closure (U : Set L)
  have he : L ≤ H.map L.subtype := by
    apply Subfield.closure_le.mpr
    intro x hx
    refine Subfield.mem_map.mpr ⟨a ⟨x,hx⟩,Subfield.subset_closure ?_,rfl⟩
    exact Finset.mem_image_of_mem a (Finset.mem_univ _)
  refine ⟨U,eq_top_iff.mpr ?_⟩
  intro x _
  exact (Subfield.map_mem_map L.subtype).mp (he x.prop)

theorem generated_iff (q d : ℕ) :
    (∀ (L : Type) [Field L], Generated L → Vanishes L q d) ↔
    (∀ (L : Type) [Field L], Vanishes L q d) := by
  constructor
  · intro h L _
    apply local_to_global
    intro T
    exact ⟨Subfield.closure (T : Set L),fun _ hx => Subfield.subset_closure hx,
      h _ (generated_closure T)⟩
  · exact fun h L _ _ => h L

theorem all_generated :
    BeilinsonSoule ↔ ∀ (L : Type) [Field L], Generated L →
      ∀ q d : ℕ, 0 < q → 2*q ≤ d → Vanishes L q d := by
  refine ⟨fun h L _ _ q d => h L q d,?_⟩
  intro h F _ q d hq hd
  exact (generated_iff q d).mp (fun L _ hL => h L hL q d hq hd) F

theorem algebraic (k : Type) [Field k] [Finite k]
    (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
    (q d : ℕ) (hd : 0 < d) : Vanishes F q d := by
  let _ : Algebra.IsIntegral k F := Algebra.IsAlgebraic.isIntegral
  exact integral_vanishes k F q d hd

theorem characteristic_zero (F : Type) [Field F] [CharZero F]
    (d : ℕ) (hd : 2 ≤ d) : Vanishes F 1 d :=
  weight_one_vanishes F d hd

end WeightProof.Bounded
