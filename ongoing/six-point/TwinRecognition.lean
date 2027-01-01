import TwinSeparate

/-!
The absolute filling problem splits exactly into a test over the constants and a difference between the two independent embeddings.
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

def Exchange (T : Test r n) (F : Type) [Field F] (d : ℕ) : Prop :=
  ∀ x ∈ Cycle (special (Star F) r) d, diff (T.out _ x) ∈ Boundary _ d

theorem gives_exchange (h : Solves T (Star F) d) : Exchange T F d :=
  fun x hx => (Boundary _ _).sub_mem (push_boundary _ (h x hx)) (push_boundary _ (h x hx))

theorem gives_base (h : Solves T (Star F) d) : Solves T F d := by
  intro x hx
  have hh := h _ (push_cycle (change (std F) r) hx)
  rw [← T.commute] at hh
  obtain ⟨y,hy,he⟩ := hh
  obtain ⟨v,hv,ev,_⟩ := (standard_iff (d := d) (k := y.support.card) (T.out F x)).mp
    ⟨y,hy,he,le_rfl⟩
  exact ⟨v,hv,ev⟩

theorem recognize : Solves T (Star F) d ↔ Solves T F d ∧ Exchange T F d := by
  refine ⟨fun h => ⟨gives_base h,gives_exchange h⟩,?_⟩
  rintro ⟨hs,he⟩ x hx
  obtain ⟨v,hv,ev⟩ := he x hx
  obtain ⟨y,hy,_,w,hw,ew,_⟩ := separate (T := T) (k := v.support.card) hx ⟨v,hv,ev,le_rfl⟩
  have hz := push_boundary (SquareGL.map (std F) n) (hs y hy)
  have hh := (Boundary _ d).add_mem (show T.out _ x - push (SquareGL.map (std F) n)
      (T.out F y) ∈ Boundary _ d from ⟨w,hw,ew⟩) hz
  rwa [sub_add_cancel] at hh

theorem specializes [IsAlgClosed E] (e : E →+* K)
    (h : Solves T K d) : Solves T E d := by
  intro x hx
  apply Specialize.boundary e
  rw [T.commute]
  exact h _ (push_cycle _ hx)

theorem covered [IsAlgClosed F] [IsAlgClosed E] [Countable E]
    (e : F →+* E) (hb : Solves T F d) (he : Exchange T F d) :
    Solves T E d := by
  let _ := e.toAlgebra
  obtain ⟨f⟩ := embeds F E
  exact specializes f (recognize.mpr ⟨hb,he⟩)

#print axioms gives_exchange
#print axioms gives_base
#print axioms recognize
#print axioms specializes
#print axioms covered

end WeightProof.Twin
