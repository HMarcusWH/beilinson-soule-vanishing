import RankAverage
import FrameSurjection

/-!
Leave the final row of the mark argument open. Only a degree-zero condition remains.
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

def initial (f : Form G) : Row G V :=
  fun K => if K = [] then f else 0

omit [Group G] in
theorem initial_one (f : Form G) (a : V) : faces (initial f) [a] = f := by
  simp [faces,initial]

omit [Group G] in
theorem initial_signed (f : Form G) : Signed (initial (V := V) f) := by
  intro I a b L
  simp [initial]

inductive Ladder (B : Design G V) (f : Form G) : ℕ → ℕ → Row G V → Prop
  | start (d : ℕ) (hf : Global f) : Ladder B f 0 d (initial f)
  | next {p q : ℕ} {h g : Row G V} :
      Ladder B f p (q+1) h → Natural B g → Signed g →
      Integrates B (p+1) (q+1) (faces h) g → Ladder B f (p+1) q g

theorem ladder_natural (ht : Ladder B f p q g) : Natural B g := by
  cases ht with
  | start d hf =>
    intro a L x
    cases L <;> simp [move,initial]
    exact hf _ _
  | next _ hn _ _ => exact hn

theorem ladder_signed (ht : Ladder B f p q g) : Signed g := by
  cases ht with
  | start => exact initial_signed _
  | next _ _ hs _ => exact hs

theorem ladder_closed (ht : Ladder B f (p+1) q g)
    (hl : Full B (p+1+1) L) : Closed q (faces g L) := by
  cases ht with
  | @next _ _ h _ _ _ _ he =>
    exact closed_faces (fun K _ => faces_sq h K) he hl

def PartialExchanges (B : Design G V) (d : ℕ) :=
  ∀ p q, 2 ≤ p → 0 < q → p+q=d+1 → ∃ L, Base B p L ∧ Swap B q L

def NoTop (B : Design G V) (d : ℕ) (f : Form G) :=
  ∀ g, Ladder B f d 0 g → ∀ L, Full B (d+1) L →
    ∀ x ∈ Degree G 0, faces g L x = 0

theorem erase_partial (hr : room B d) (hs : PartialExchanges B d)
    (ho : Ordered B) (hf : NoTop B d f) (hd : p+1+q=d)
    (ht : Ladder B f p (q+1) h) (hn : Natural B g)
    (ha : Signed g) (he : Integrates B (p+1) (q+1) (faces h) g) :
    Erases B (p+1) (q+1) (faces h) := by
  induction q generalizing p h g with
  | zero =>
    have h' : d = p+1 := by omega
    subst d
    exact erase_at hn he (hf g (.next ht hn ha he))
  | succ q ih =>
    have ht' : Ladder B f (p+1) (q+1) g := .next ht hn ha he
    obtain ⟨L,hL,hT⟩ := hs (p+1+1) (q+1) (by omega) (by omega) (by omega)
    have hsg := signed_faces ha
    obtain ⟨u,hu,_,hU⟩ := integrate_swap hL (by omega) hT (natural_faces hn)
      (signed_skew B hsg) (ladder_closed ht' hL.1)
    exact erase_step hr (by omega) hn he (ih (by omega) ht' (mean_natural _ hu)
      (signed_mean _ _) (mean_integrates ho hsg hU))

theorem global_partial (hd : 0 < d) (hr : room B d) (hs : PartialExchanges B d)
    (ho : Ordered B) (hb : Base B 1 L) (hf : Global f)
    (hk : Kills (fixers B L) d f) (ht : NoTop B d f) :
    ∃ b : Form G, Global b ∧ ∀ x ∈ Degree G d, b (raw x) = f x := by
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
    obtain ⟨t,ht,ht',hi⟩ := erase_partial hr hs ho ht (by omega) h0 (mean_natural _ hg)
      (signed_mean _ _) (mean_integrates ho (signed_faces (initial_signed _)) he)
    obtain ⟨μ,hμ⟩ := generic_eval hr
    let b := insertMark B μ t
    have eq : b [] = t L := by
      have h := hb.1.2
      have hx : faces b L = t L := faces_insert hμ hd ht' hb.1
      match L with
      | [] | _::_::_ => simp at h
      | [_] => rwa [faces,faces,sub_zero] at hx
    refine ⟨b [],fun a x => natural_insert μ ht a [] x,?_⟩
    rw [eq,← hh]
    exact hi L hb.1

#print axioms initial_one
#print axioms initial_signed
#print axioms ladder_natural
#print axioms ladder_signed
#print axioms ladder_closed
#print axioms erase_partial
#print axioms global_partial

end WeightProof.Frame
