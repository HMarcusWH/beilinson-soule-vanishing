import FieldSource

/-!
Transfer a single natural chain operator on determinant-one inputs. No coefficient bound is needed.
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


open Filter SixPoint.Elimination PatternTransfer AbelianGrowth Compact
local notation "UF" => Filter.hyperfilter ℕ
local notation "𝓤" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {R S : Type} [CommRing R] [CommRing S]

structure Test (r n : ℕ) where
  out : ∀ (R : Type) [CommRing R], Chain (special R r) →ₗ[ℚ] Chain (SquareGL R n)
  commute : ∀ {R S : Type} [CommRing R] [CommRing S] (a : R →+* S) x,
    push (SquareGL.map a n) (out R x) = out S (push (change a r) x)

def Solves (T : Test r n) (F : Type) [Field F] (d : ℕ) : Prop :=
  ∀ x ∈ Cycle (special F r) d, T.out F x ∈ Boundary _ d

def Cost (T : Test r n) (F : Type) [Field F] (d m k : ℕ) : Prop :=
  ∀ x ∈ Cycle (special F r) d, x.support.card ≤ m → Filled d k (T.out F x)

def Uniform (T : Test r n) (d m : ℕ) : Prop :=
  ∃ k, ∀ (F : Type) [Field F], Cost T F d m k

def FiniteCost (T : Test r n) (d m : ℕ) : Prop :=
  ∃ k, ∀ (F : Type) [Field F] [Finite F], Cost T F d m k

variable (A : ℕ → Type) [∀ i, Field (A i)]

theorem cycles (d r : ℕ) (D : Finset (Slat (special (∀ i, A i) r))) :
    ∀ᶠ i in 𝓤, ∀ z ∈ On D, z ∈ Graded _ d →
      (push (reduceAt A r) z ∈ Cycle _ d ↔ push (sampleAt A r i) z ∈ Cycle _ d) := by
  obtain ⟨B,hB⟩ := image_on bd D
  refine (eventually_push (reduceAt A r) (sampleAt A r) (equal A r) B).mono ?_
  intro i hi z hz hg
  constructor
  · intro h
    refine ⟨push_graded _ hg,?_⟩
    show bd (push (sampleAt A r i) z) = 0
    rw [bd_push]
    exact (hi _ (hB _ hz)).mp (by rw [← bd_push]; exact h.2)
  intro h
  refine ⟨push_graded _ hg,?_⟩
  show bd (push (reduceAt A r) z) = 0
  rw [bd_push]
  exact (hi _ (hB _ hz)).mpr (by rw [← bd_push]; exact h.2)

theorem uniform {T : Test r n} (h : ∀ (F : Type) [Field F], Solves T F d)
    (m : ℕ) : Uniform T d m := by
  by_contra hn
  unfold Uniform Cost at hn
  push Not at hn
  choose F inst x hx hm bad using hn
  obtain ⟨D,X,hX⟩ := lift_family (sampleAt F r) (assemble F r) x (fun i => (hx i).1) hm
  obtain ⟨B,hB⟩ := image_on (T.out (∀ i, F i)) D
  obtain ⟨k,hk⟩ := eventually_fill UF (QuotientMap F n) (Ev F n)
    (Residue.map_eq_iff F UF n) (Residue.map_surjective F UF n) d B
  have large : ∀ᶠ i in 𝓤, k ≤ i :=
    (eventually_ge_atTop _).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,hi,hfill,hki⟩ := ((cycles F d r D).and (hk.and large)).exists
  obtain ⟨hz,tz,ez⟩ := hX i
  have ht := (hi _ tz hz).mpr (by rw [ez];exact hx i)
  have he : push (QuotientMap F n) (T.out _ (X i)) ∈ Boundary _ d := by
    rw [QuotientMap,T.commute]
    exact h _ _ ht
  obtain ⟨y,hy,e,hk'⟩ := hfill _ (hB _ tz) he
  rw [Ev,T.commute] at e
  exact bad i ⟨y,hy,e.trans (congrArg (T.out _) ez),hk'.trans hki⟩

theorem residue [∀ i, Finite (A i)] {T : Test r n} (h : ∀ m, FiniteCost T d m) :
    Solves T (Residue.K A UF) d := by
  intro x hx
  obtain ⟨X,hX,rfl⟩ := lift_one _ (onto A r) hx.1
  obtain ⟨k,hk⟩ := h X.support.card
  rw [reduceAt,← T.commute]
  refine reflect_fill (QuotientMap A n) (Ev A n)
    (Residue.map_eq_iff A UF n) (Residue.glue A n) _ (B := k) ?_
  refine (cycles A d r X.support).mono ?_
  intro i hi
  rw [Ev,T.commute]
  exact hk _ _ ((hi _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)) hX).mp hx)
    (push_cost _ _)

#print axioms cycles
#print axioms uniform
#print axioms residue

end WeightProof.FieldTest
