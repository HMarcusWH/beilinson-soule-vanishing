import Elimination
import PolarSpecial

/-!
Ordinary circuits use only the last column of the earlier elimination
theorem. The two unused chain slots vanish identically.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.OneCycle

open WeightProof.Polar WeightProof.Cone

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


open SixPoint.Elimination

def Circuit (d : ℕ) (x : Chain G) : Prop :=
  ∀ y ∈ Cycle G d, y.support ⊆ x.support → ∃ t : ℚ, y = t • x

def price (d m : ℕ) : ℕ := budget m (height (d-1) 0)

def IntegralCircuit (d m : ℕ) (x : Chain G) : Prop :=
  x.support.card ≤ m ∧ Mass (price d m) x ∧ Circuit d x

theorem unused (x : Chain G) :
    Witness d (MonoidHom.id G) (MonoidHom.id G) 0 0 0 x ↔ x ∈ Cycle G (d+1) := by
  simp only [Witness,Submodule.zero_mem,map_zero,sub_zero,smul_zero,true_and]
  rfl

theorem ordinary {m : ℕ} {x : Chain G}
    (h : Generator m d (MonoidHom.id G) (MonoidHom.id G) 0 (0,0,x)) :
    x ∈ Cycle G (d+1) ∧ IntegralCircuit (d+1) m x := by
  obtain ⟨hw,hc,⟨i,j,k,hk,_,_,u,hu,he⟩,ht⟩ := h
  change _ + x.support.card ≤ m at hc
  refine ⟨(unused _).mp hw,(Nat.le_add_left _ _).trans hc,⟨u,?_,he⟩,?_⟩
  · rw [price,Nat.add_sub_cancel]
    exact hu.trans ((Nat.le_add_left _ _).trans hk)
  intro y hy sub
  obtain ⟨q,hq⟩ := ht 0 0 y ((unused y).mpr hy) (Finset.Subset.refl _)
    (Finset.Subset.refl _) sub
  exact ⟨q,congrArg (fun t => t.2.2) hq⟩

theorem circuit_inside (hd : 0 < d) {x : Chain G} (hx : x ∈ Cycle G d)
    {W : Submodule ℚ (Chain G)} (hn : x ∉ W) :
    ∃ z ∈ Cycle G d, z ∉ W ∧ z.support ⊆ x.support ∧
      IntegralCircuit d x.support.card z := by
  cases d with
  | zero => omega
  | succ d =>
    have hh : (0 : Chain G).support.card + (0 : Chain (G × G)).support.card +
        x.support.card ≤ x.support.card := by simp
    obtain ⟨T,g,f,_,hg,he⟩ := decompose_inside ((unused _).mpr hx) hh
    by_contra hn'
    apply hn
    have e : x = ∑ i ∈ T, f i • (g i).2.2 := by
      simpa only [Prod.snd_sum,Prod.smul_snd] using congrArg (fun t => t.2.2) he
    rw [e]
    refine W.sum_mem fun i hi => W.smul_mem _ ?_
    obtain ⟨h,h₁,h₂,h₃⟩ := hg i hi
    have e₁ : (g i).1 = 0 := Finsupp.support_eq_empty.mp (Finset.Subset.antisymm
      (by simpa only [Finsupp.support_zero] using h₁) (Finset.empty_subset _))
    have e₂ : (g i).2.1 = 0 := Finsupp.support_eq_empty.mp (Finset.Subset.antisymm
      (by simpa only [Finsupp.support_zero] using h₂) (Finset.empty_subset _))
    have ee : g i = (0,0,(g i).2.2) := Prod.ext e₁ (Prod.ext e₂ rfl)
    rw [ee] at h
    obtain ⟨hz,hg'⟩ := ordinary h
    exact Classical.byContradiction fun hp => hn' ⟨_,hz,hp,h₃,hg'⟩

theorem circuit_class (hd : 0 < d) {W : Submodule ℚ (Hom G d)}
    {x : Hom G d} (hn : x ∉ W) :
    ∃ (m : ℕ) (z : Cycle G d), cl d z ∉ W ∧ IntegralCircuit d m z.val := by
  obtain ⟨y,rfl⟩ := cl_surj d x
  have hh : y.val ∉ Grid.chainSpace W := fun h => hn ((Grid.chain_iff y.property).mp h)
  obtain ⟨z,hz,hn,_,hc⟩ := circuit_inside hd y.property hh
  exact ⟨_,⟨z,hz⟩,fun h => hn ((Grid.chain_iff hz).mpr h),hc⟩

#print axioms unused
#print axioms ordinary
#print axioms circuit_inside
#print axioms circuit_class

end WeightProof.OneCycle
