import PaintRank
import OneRank

/-!
Represent homology functionals and the first nonzero weight test by a single scalar configuration cocycle.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


open WeightProof.Grid WeightProof.Integral
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate

open WeightProof.OneCycle

variable {B : Design G V} {H : Type} [Group H] {L : List V} {w : ℕ}

def Accounts (B : Design G V) (d : ℕ) (t : List V → ℚ) (ℓ : Hom G d →ₗ[ℚ] ℚ) :=
  ∀ x : Cycle G d, ∀ S, Within S x.val → ∀ (A : List V) (b : V), A.length = d → Ready B S (A ++ [b]) →
    evaluate B b A t x.val = ℓ (cl d x)

theorem lift_functional (K : Subgroup G) (ℓ : Hom G d →ₗ[ℚ] ℚ)
    (hi : ∀ y, ℓ (fwd d K.subtype y) = 0) :
    ∃ f : Form G, Global f ∧ Kills K d f ∧ ∀ z : Cycle G d, f z.val = ℓ (cl d z) := by
  obtain ⟨b,hb⟩ := (ℓ.comp (cl d)).exists_extend
  have he (z : Cycle G d) : b z.val = ℓ (cl d z) := LinearMap.congr_fun hb z
  refine ⟨b.comp N,?_,?_,?_⟩
  · intro a y
    simp only [shift,LinearMap.comp_apply,N_send]
  · intro x hx hr
    obtain ⟨z,hz,hz',_⟩ := from_subgroup hx hr
    let y : Cycle K d := ⟨z,hz⟩
    have hh := he (⟨N x - push K.subtype z,boundary_le hz'⟩ : Cycle G d)
    rw [(cl_zero _ _).mpr hz',map_zero] at hh
    change b (N x - push K.subtype z) = 0 at hh
    rw [map_sub,sub_eq_zero] at hh
    rw [LinearMap.comp_apply,hh]
    exact (he (pushCycle d K.subtype y)).trans (hi (cl d y))
  · intro z
    rw [LinearMap.comp_apply,N_eq z.property.1]
    exact he z

theorem dual_config (hd : 0 < d) (hr : CanRise B d) (ho : Ordered B) (hb : Base B 1 L)
    (ℓ : Hom G d →ₗ[ℚ] ℚ) (hi : ∀ y, ℓ (fwd d (fixers B L).subtype y) = 0) :
    ∃ t, Config B d t ∧ Accounts B d t ℓ := by
  obtain ⟨f,hf,hk,hl⟩ := lift_functional _ ℓ hi
  obtain ⟨t,ht,he⟩ := represent hd hr ho hb hf hk
  exact ⟨t,ht,fun x S hw A b hp ha => (he _ x.property S hw A b hp ha).trans (hl x)⟩

theorem first_last (hm : First F d w (n+1)) (y : Hom (Last F n) d) :
    detect w (MonoidHom.id _) (fwd d (Last F n).subtype y) = 0 := by
  have hh := detect_pad (d := d) (q := w) (Nat.le_succ n) (MonoidHom.id (Single F n))
  rw [MonoidHom.comp_id] at hh
  rw [last_fwd,← fwd_fwd,detect_comp,MonoidHom.id_comp,hh]
  exact Classical.byContradiction fun ht => hm _ (Nat.lt_succ_self n) ⟨_,ht⟩

theorem detects_config (hd : 0 < d) (hn : 0 < n) (hm : First F d w n)
    (ℓ : Weight F d w →ₗ[ℚ] ℚ) :
    ∃ t, Config (arbitraryRows F n) d t ∧ Accounts (arbitraryRows F n) d t
      (ℓ.comp (detect w (MonoidHom.id _))) := by
  cases n with
  | zero => omega
  | succ n =>
    refine dual_config hd (general_rise _ _ _) (general_ordered _ _)
      (general_base hn (last_base F n)) _ ?_
    intro y
    exact (congrArg ℓ (first_last hm y)).trans (map_zero _)

#print axioms lift_functional
#print axioms dual_config
#print axioms first_last
#print axioms detects_config

end WeightProof.Frame
