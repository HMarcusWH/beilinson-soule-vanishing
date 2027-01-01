import FieldFinite

/-!
Two embeddings of one ultrapower in its next ultrapower. A fixed algebraically closed ground field covers all countable extensions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Twin

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

open WeightProof.Newton


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]


open WeightProof.FieldTest

variable {E K : Type} [Field E] [Field K] {T : Test r n}

abbrev seq (F : Type) (_ : ℕ) := F
abbrev Star (F : Type) [Field F] := Residue.K (seq F) UF

def constant (F : Type) [Field F] : F →+* (ℕ → F) := RingHom.pi fun _ => RingHom.id F

def std (F : Type) [Field F] : F →+* Star F := (Residue.φ (seq F) UF).comp (constant F)

def left (F : Type) [Field F] : Star F →+* Star (Star F) := std (Star F)

def right (F : Type) [Field F] : Star F →+* Star (Star F) :=
  Residue.map (seq F) (seq (Star F)) UF fun _ => std F

theorem agree (x : F) : left F (std F x) = right F (std F x) := rfl

theorem point (F : Type) [Field F] [IsAlgClosed F] (R : Type) [CommRing R] [Nontrivial R] [Algebra F R]
    [Algebra.FiniteType F R] : Nonempty (R →ₐ[F] F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  let _ := finite_of_finite_type_of_isJacobsonRing F (R ⧸ m)
  let _ := Algebra.IsAlgebraic.of_finite F (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[F] F).comp (Ideal.Quotient.mkₐ F m)⟩

theorem embeds (F k : Type) [Field F] [Field k] [IsAlgClosed F] [Algebra F k] [Countable k] :
    Nonempty (k →+* Star F) := by
  classical
  obtain ⟨a, ha⟩ := exists_surjective_nat k
  let R (i : ℕ) := Algebra.adjoin F (a '' Set.Iio i)
  have : ∀ i, Algebra.FiniteType F (R i) :=
    fun i => Algebra.FiniteType.adjoin_of_finite ((Set.finite_Iio i).image a)
  have mem (x : k) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x ∈ R i := by
    obtain ⟨n, rfl⟩ := ha x
    exact ((eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono
      fun _ hi => Algebra.subset_adjoin (Set.mem_image_of_mem a hi)
  let f (i : ℕ) : R i →+* F := (Classical.choice (point F (R i))).toRingHom
  let g (x : k) (i : ℕ) : F := if h : x ∈ R i then f i ⟨x,h⟩ else 0
  have good (x : k) (i : ℕ) (h : x ∈ R i) : g x i = f i ⟨x,h⟩ := by
    simp only [g, dite_eq_left h]
  refine ⟨{
    toFun := fun x => Residue.φ (seq F) (hyperfilter ℕ) (g x)
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_ }⟩
  · have h : g 1 = 1 := funext fun i =>
      (good 1 i (R i).one_mem).trans (map_one (f i))
    rw [h, map_one]
  · intro x y
    rw [← map_mul, Residue.eq_iff]
    refine ((mem x).and (mem y)).mono fun i hi => ?_
    rw [Pi.mul_apply, good x i hi.1, good y i hi.2, good _ i ((R i).mul_mem hi.1 hi.2)]
    exact map_mul (f i) ⟨x,hi.1⟩ ⟨y,hi.2⟩
  · have h : g 0 = 0 := funext fun i =>
      (good 0 i (R i).zero_mem).trans (map_zero (f i))
    rw [h, map_zero]
  · intro x y
    rw [← map_add, Residue.eq_iff]
    refine ((mem x).and (mem y)).mono fun i hi => ?_
    rw [Pi.add_apply, good x i hi.1, good y i hi.2, good _ i ((R i).add_mem hi.1 hi.2)]
    exact map_add (f i) ⟨x,hi.1⟩ ⟨y,hi.2⟩

#print axioms agree
#print axioms point
#print axioms embeds

end WeightProof.Twin
