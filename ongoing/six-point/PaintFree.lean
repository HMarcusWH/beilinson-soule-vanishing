import PaintPalette

/-!
A freely transported choice of a bar vertex integrates any positive vertical degree.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {S : Finset G} {A : List V} {a b : V} {z : Chain G}


def Centered (B : Design G V) (p : ℕ) :=
  ∃ c : List V → G, ∀ L, Full B p L → ∀ u, c (move B u L) = c L * u

theorem integrate_center (hc : Centered B p) (hn : Natural B h)
    (ht : ∀ L, Full B p L → Closed (q+1) (h L)) :
    ∃ g, Natural B g ∧ Integrates B p (q+1) h g := by
  obtain ⟨c,hc⟩ := hc
  let g : Row G V := fun L => if Full B p L then (h L).comp (cone (c L)) else 0
  refine ⟨g,?_,?_⟩
  · intro u K x
    by_cases hk : Full B p K
    · simp only [g,ite_eq_left hk,ite_eq_left (move_full B hk u),LinearMap.comp_apply,hc _ hk]
      change h _ (cone (c K * u) (send (fun v => v*u) x)) = _
      rw [← send_cone (fun v => v*u) (c K)]
      exact hn u K _
    have ht' : ¬Full B p (move B u K) := by
      intro hw
      have hw' := move_full B hw u⁻¹
      rw [← move_mul,mul_inv_cancel,move_one] at hw'
      exact hk hw'
    simp [g,hk,ht']
  · intro K hk x hx
    have hh := ht K hk _ (cone_degree (c K) hx)
    rw [raw_cone,eps_zero (by omega) hx,zero_smul,sub_zero,map_sub,sub_eq_zero] at hh
    simp only [g,ite_eq_left hk,LinearMap.comp_apply]
    exact hh.symm

def CanRise (B : Design G V) (d : ℕ) :=
  ∀ p q, 2 ≤ p → 0 < q → p+q=d+1 → (∃ L, Base B p L ∧ Swap B q L) ∨ Centered B p

theorem rise_step (hr : CanRise B d) (ho : Ordered B) (hd : p+1+(q+1)=d)
    (ht : Ladder B f (p+1) (q+1) h) : ∃ g, Ladder B f (p+1+1) q g := by
  have hn := natural_faces (ladder_natural ht)
  have hs := signed_faces (ladder_signed ht)
  have hh : ∃ g, Natural B g ∧ Integrates B (p+1+1) (q+1) (faces h) g := by
    rcases hr (p+1+1) (q+1) (by omega) (by omega) (by omega) with ⟨K,hK,hS⟩ | he
    · obtain ⟨g,hg,_,hv⟩ := integrate_swap hK (by omega) hS hn
        (signed_skew _ hs) (ladder_closed ht hK.1)
      exact ⟨g,hg,hv⟩
    exact integrate_center he hn (fun _ => ladder_closed ht)
  obtain ⟨g,hg,hv⟩ := hh
  exact ⟨_,.next ht (mean_natural _ hg) (signed_mean _ _) (mean_integrates ho hs hv)⟩

theorem rise_all (hr : CanRise B d) (ho : Ordered B) (hd : p+1+q=d)
    (ht : Ladder B f (p+1) q h) : ∃ g, Ladder B f d 0 g := by
  induction q generalizing p h with
  | zero => rw [← hd]; exact ⟨h,ht⟩
  | succ q ih =>
    obtain ⟨g,hg⟩ := rise_step hr ho hd ht
    exact ih (by omega) hg

theorem make_ladder (hd : 0 < d) (hr : CanRise B d) (ho : Ordered B) (hb : Base B 1 L)
    (hf : Global f) (hk : Kills (fixers B L) d f) :
    ∃ g, Ladder B f d 0 g := by
  cases d with
  | zero => omega
  | succ q =>
    have h0 : Ladder B f 0 (q+1) (initial f) := .start _ hf
    have hh : faces (initial f) L = f := by
      have hl := hb.1.2
      match L with
      | [] | _::_::_ => simp at hl
      | [a] => exact initial_one _ _
    have hn := natural_faces (ladder_natural h0)
    obtain ⟨g,hg,he⟩ := integrate_orbit hb hn (q := q+1) (by rwa [hh])
    exact rise_all hr ho (p := 0) (q := q) (by omega) (.next h0 (mean_natural _ hg)
      (signed_mean _ _) (mean_integrates ho (signed_faces (initial_signed _)) he))

#print axioms integrate_center
#print axioms rise_step
#print axioms rise_all
#print axioms make_ladder

end WeightProof.Frame
