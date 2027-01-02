import FieldCopies

/-!
The degree-controlled Newton projection commutes with arbitrary ring maps.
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

def endStep (R : Type) [CommRing R] (m d w i : ℕ) :
    Chain (SquareGL R m) →ₗ[ℚ] Chain (SquareGL R (cap m d)) :=
  if h : 2*d ≤ m ∧ i < d then factor d m w (i+1) •
    ((push (SquareGL.pad R (width_le h.1 h.2))).comp (push ((lambda m (i+1)).gl R))) else 0

def finish (R : Type) [CommRing R] (m d w : ℕ) :=
  ∑ i ∈ Finset.range d, endStep R m d w i

theorem finish_commutes (a : R →+* S) (x : Chain (SquareGL R m)) :
    push (SquareGL.map a _) (finish R m d w x) = finish S m d w (push (SquareGL.map a _) x) := by
  rw [finish,finish,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : 2*d ≤ m ∧ i < d
  · simp only [endStep,dite_eq_left he,LinearMap.smul_apply,
      LinearMap.comp_apply,map_smul,padded,represented]
  simp only [endStep,dite_eq_right he,LinearMap.zero_apply,map_zero]

theorem finish_val (w : ℕ) (x : Bar F d m) :
    finish F m d w x.val = (extractor F m d w x).val := by
  change _ = (Cycle _ d).subtype (extractor F m d w x)
  rw [finish,extractor,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : 2*d ≤ m ∧ i < d
  · rw [endStep,exteriorStep,dite_eq_left he,dite_eq_left he]
    rfl
  rw [endStep,exteriorStep,dite_eq_right he,dite_eq_right he]
  rfl

def newton (n d w : ℕ) : Test n (cap (n*d) d) where
  out R := (finish R (n*d) d w).comp ((start R d n).comp (push (special R n).subtype))
  commute := by
    intro R S _ _ a x
    simp only [LinearMap.comp_apply,finish_commutes,start_commutes,included]

theorem newton_val (w : ℕ) (x : Cycle (SGroup F n) d) :
    (newton n d w).out F x.val = (result w x).val := by
  let y := pushCycle d (SGroup F n).subtype x
  change finish F (n*d) d w (start F d n y.val) = _
  rw [start_val,finish_val]
  rfl

theorem newton_solves (hd : 0 < d) (hn : 2 ≤ n) (h : Vanishes F w d) :
    Solves (newton n d w) F d := by
  intro x hx
  let y : Cycle (SGroup F n) d := ⟨x,hx⟩
  rw [newton_val w y]
  rcases finite_or_infinite F with hf|hf
  · have := hf
    let _ := Fintype.ofFinite (SquareGL F (cap (n*d) d))
    exact finite_boundary hd (result w y).property
  rw [result_iff hd hn]
  by_contra ht
  exact ((seen_iff hd).mpr ⟨n,seen_rep ht⟩) h

theorem special_rank [IsAlgClosed F] (hw : 2 ≤ w) (hd : 2*w ≤ d) (he : Earlier F w)
    (h : Solves (newton (d-1) d w) F d) : Vanishes F w d := by
  by_contra ht
  obtain ⟨n,hs⟩ := (seen_iff (by omega)).mp ht
  obtain ⟨_,x,hx⟩ := special_seen (by omega) hw (noSplit he hd) (seen_lower (by omega) hs)
  obtain ⟨y,rfl⟩ := cl_surj d x
  have hh := h _ y.property
  rw [newton_val w y,result_iff (by omega) (by omega)] at hh
  exact hx hh

#print axioms finish_commutes
#print axioms finish_val
#print axioms newton_val
#print axioms newton_solves
#print axioms special_rank

end WeightProof.FieldTest
