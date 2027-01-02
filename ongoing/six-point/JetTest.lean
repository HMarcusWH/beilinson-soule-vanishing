import JetPowers
import JetModels

/-!
The stable primitive statement is equivalent to boundedness along one tower of finite rings for each integral model and input.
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

variable {S : Type} [CommRing S] [IsDomain S]

open WeightProof.BoundaryDegree
variable {r : ℕ} {T : Test r n}

/-- No bound is shared by different rings or even by different input cycles. -/
def LocalTest (T : Test r n) (d : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A],
    ∀ x ∈ Cycle (special A r) d, OneTower (T.out A x) d

theorem local_of_fields (h : Universal T d) : LocalTest T d := by
  intro A _ _ _ x hx
  apply tower_of_generic
  rw [Test.commute]
  exact h _ _ (push_cycle _ hx)

theorem fields_of_local (h : LocalTest T d) {F : Type} [Field F] [IsAlgClosed F] :
    Solves T F d := by
  intro x hx
  obtain ⟨A,ar,ad,af,a,ha,y,hy,he,_⟩ := model x hx
  obtain ⟨I,hI,_,m,hm⟩ := h A y hy
  let _ := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨v,hv,hh,_⟩ := reflect_powers hI.ne_top ha _ hm
  rw [Test.commute,he] at hh
  exact ⟨v,hv,hh⟩

theorem closures (h : LocalTest T d) : Closures T d :=
  fun _ _ _ => fields_of_local h

theorem all_iff : BeilinsonSoule ↔ Require LocalTest :=
  ⟨fun h => require_map (fun _ hu => local_of_fields hu) (universal h),
   fun h => of_closures (require_map (fun _ hu => closures hu) h)⟩

#print axioms local_of_fields
#print axioms fields_of_local
#print axioms closures
#print axioms all_iff

end WeightProof.Jets
