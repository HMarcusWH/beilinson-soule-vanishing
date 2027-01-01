import SpreadRelation
import SpreadSelect

/-!
Finite-field relations for lists of inputs apply over every countable algebraically closed field with exactly the same three bounds.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Spread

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

open WeightProof.Twin

variable {α : Type} [Fintype α]

def Small (d m : ℕ) (u : α → Chain G) :=
  ∀ a, u a ∈ Cycle _ d ∧ (u a).support.card ≤ m

def Constraint (T : Test r n) (d m k : ℕ) (α : Type) [Fintype α] : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (u : α → Chain (special F r)), Small d m u →
    Relation d k (fun a => push (Growth.inc F n) (T.out _ (u a)))

theorem in_residue (A : ℕ → Type) [∀ i, Field (A i)] [∀ i, Finite (A i)]
    (h : Constraint T d m k α)
    (u : α → Chain (special (Residue.K A UF) r)) (hu : Small d m u) :
    Relation d k (fun a => push (SquareGL.map (embedding A) n) (T.out _ (u a))) := by
  choose v hv ev cv using fun a => lift_small _ (onto A r) (hu a).1.1
  have he : u = fun a => push (reduceAt A r) (v a) := funext fun a => (ev a).symm
  rw [he]
  refine limit_relation _ _ ?_
  have hi : ∀ᶠ i in 𝓤, ∀ a, push (sampleAt A r i) (v a) ∈ Cycle _ d := by
    refine eventually_all.mpr fun a => (cycles A d r (v a).support).mono fun i hj => ?_
    exact (hj _ ((Finsupp.mem_supported _ _).mpr (Set.Subset.refl _)) (hv a)).mp
      (by rw [ev];exact (hu a).1)
  exact hi.mono fun i hs => h (A i) _ fun a =>
    ⟨hs a,(push_cost _ _).trans ((cv a).trans (hu a).2)⟩

theorem in_closure [IsAlgClosed F] [Countable F] (h : Constraint T d m k α)
    (u : α → Chain (special F r)) (hu : Small d m u) :
    Relation d k (fun a => T.out _ (u a)) := by
  obtain ⟨A,fields,fin,⟨a⟩⟩ := Approximation.embeds F
  let v := fun i => push (change a r) (u i)
  have hv : Small d m v := fun i =>
    ⟨push_cycle _ (hu i).1,(push_cost _ _).trans (hu i).2⟩
  obtain ⟨c,hc,he⟩ := in_residue A h v hv
  refine ⟨c,hc,(Specialize.invariant ((embedding A).comp a) _).mp ?_⟩
  simp only [map_sum,map_smul]
  simp only [v,← T.commute,push_push] at he
  exact he

def RankBound (T : Test r n) (d m : ℕ) : Prop :=
  ∃ N k : ℕ, Constraint T d m k (Fin N)

theorem exchange (F : Type) [Field F] [IsAlgClosed F] [Countable F]
    (h : ∀ m, RankBound T d m) : Exchange T F d := by
  intro x hx
  by_contra hn
  obtain ⟨X,hX,cX,f,D,valid,esc⟩ := select hx hn
  obtain ⟨N,k,hk⟩ := h x.support.card
  let g := fun a : Fin N => k + a.val
  let u : Fin N → Chain (special F r) := fun a => push (sampleAt (seq F) r (f (g a))) X
  have hu : Small d x.support.card u := fun a =>
    ⟨valid (g a),(push_cost (sampleAt (seq F) r (f (g a))) X).trans cX⟩
  obtain ⟨c,hc,he⟩ := in_closure hk u hu
  have he' : Filled d k (∑ a, c a • (Out T X ∘ f) (g a)) := by
    simpa only [Out,Function.comp_apply,Ev,T.commute,u,sampleAt] using he
  have hi : Set.InjOn g (Finset.univ : Finset (Fin N)) :=
    fun _ _ _ _ h' => Fin.ext (Nat.add_left_cancel h')
  apply hc
  exact funext fun a => escapes_linear esc hi (fun _ _ => Nat.le_add_right _ _) c he'
    a (Finset.mem_univ _)

#print axioms in_residue
#print axioms in_closure
#print axioms exchange

end WeightProof.Spread
