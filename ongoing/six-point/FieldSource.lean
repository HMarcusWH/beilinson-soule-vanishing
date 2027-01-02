import TwoCircuits
import ExactResidue

/-!
Lifting determinant-one matrices to sequences with determinant one at every index.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.FieldTest

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]

abbrev special (R : Type) [CommRing R] (n : ℕ) : Subgroup (SquareGL R n) :=
  (Matrix.GeneralLinearGroup.det : SquareGL R n →* Rˣ).ker

theorem mem_special (g : SquareGL R n) : g ∈ special R n ↔ g.val.det = 1 := by
  rw [special,MonoidHom.mem_ker,Units.ext_iff]
  rfl

theorem det_map (a : R →+* S) (g : SquareGL R n) :
    (SquareGL.map a n g).val.det = a g.val.det := (RingHom.map_det _ _).symm

def change (a : R →+* S) (n : ℕ) : special R n →* special S n :=
  ((SquareGL.map a n).comp (special R n).subtype).codRestrict (special S n) fun g =>
    (mem_special _).mpr ((det_map a g.val).trans (by rw [(mem_special _).mp g.property,map_one]))

theorem change_inc (a : R →+* S) (n : ℕ) :
    (special S n).subtype.comp (change a n) =
      (SquareGL.map a n).comp (special R n).subtype := rfl

variable (A : ℕ → Type) [∀ i, Field (A i)]

abbrev sampleAt (n i : ℕ) := change (Pi.evalRingHom A i) n
abbrev reduceAt (n : ℕ) := change (Residue.φ A UF) n

theorem assemble (n : ℕ) (g : ∀ i, special (A i) n) :
    ∃ t, ∀ i, sampleAt A n i t = g i := by
  obtain ⟨x,hx⟩ := Residue.glue A n (fun i => (g i).val)
  have he : x ∈ special (∀ i, A i) n := by
    apply (mem_special _).mpr
    funext i
    have hh := det_map (Pi.evalRingHom A i) x
    rw [hx] at hh
    exact hh.symm.trans ((mem_special _).mp (g i).property)
  exact ⟨⟨x,he⟩,fun i => Subtype.ext (hx i)⟩

theorem equal (n : ℕ) (x y : special (∀ i, A i) n) :
    reduceAt A n x = reduceAt A n y ↔
      ∀ᶠ i in 𝓤, sampleAt A n i x = sampleAt A n i y := by
  simp only [Subtype.ext_iff]
  exact Residue.map_eq_iff A UF n x.val y.val

theorem onto (n : ℕ) : Function.Surjective (reduceAt A n) := by
  intro g
  obtain ⟨x,hx⟩ := Residue.map_surjective A UF n g.val
  have he : ∀ᶠ i in 𝓤, Ev A n i x ∈ special (A i) n := by
    have hh := (det_map (Residue.φ A UF) x).symm
    rw [hx,(mem_special _).mp g.property,← map_one (Residue.φ A UF),Residue.eq_iff] at hh
    exact hh.mono fun i hi => (mem_special _).mpr ((det_map _ _).trans hi)
  let a (i : ℕ) : special (A i) n :=
    if h : Ev A n i x ∈ special (A i) n then ⟨Ev A n i x,h⟩ else 1
  obtain ⟨y,hy⟩ := assemble A n a
  refine ⟨y,Subtype.ext (((Residue.map_eq_iff A UF n y.val x).mpr ?_).trans hx)⟩
  refine he.mono fun i hi => ?_
  have h := hy i
  rw [show a i = ⟨Ev A n i x,hi⟩ by unfold a;rw [dite_eq_left hi]] at h
  exact congrArg Subtype.val h

#print axioms mem_special
#print axioms det_map
#print axioms change_inc
#print axioms assemble
#print axioms equal
#print axioms onto

end WeightProof.FieldTest
