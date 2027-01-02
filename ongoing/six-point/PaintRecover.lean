import PaintScalar

/-!
Horizontal contraction of a configuration cocycle produces a bar functional with exactly the same evaluations on cycles.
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

open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate

open WeightProof.Grid

variable {t : List V → ℚ} {μ : (V → ℚ) →ₗ[ℚ] ℚ}

theorem shifted_flat (hm : Evaluates B (d+1) μ) (hp : p ≤ d)
    (ht : Flat B (p+1) h) (hv : up h = 0) : Flat B p (up (insertMark B μ h)) := by
  intro K hk
  rw [← up_faces]
  apply LinearMap.ext
  intro x
  rw [up_apply,faces_insert hm (by omega) ht hk]
  change up h K x = _
  rw [hv]
  rfl

theorem read_row (hm : Evaluates B (d+1) μ) (hp : p ≤ d)
    (ht : Flat B (p+1) h) (hz : z ∈ Cycle G d) (hw : Within S z)
    (hl : A.length = p) (ha : Ready B S (A ++ [b])) :
    reading B b A h z = reading B b A (faces (insertMark B μ h)) z := by
  refine read_congr (q := d-p) (by rw [hl,Nat.sub_add_cancel hp];exact graded_le hz.1) hw ?_
  intro K hk _ _ _
  rw [faces_insert hm (by omega) ht (show Full B (p+1) K from
    ⟨ready_good ha hk,by rw [pool_length hk,List.length_append,hl];rfl⟩)]

theorem recover_row (hm : Evaluates B (d+1) μ) (hd : 0 < d) (hp : p ≤ d)
    (hb : Full B 1 L) (hn : Natural B h) (ht : Flat B (p+1) h) (hv : up h = 0)
    (hh : p < d → ∃ g, Natural B g ∧ h = up g) :
    ∃ f : Form G, Global f ∧ Kills (fixers B L) d f ∧
      ∀ z ∈ Cycle G d, ∀ S, Within S z → ∀ (A : List V) (b : V),
        A.length = p → Ready B S (A ++ [b]) → reading B b A h z = f z := by
  induction p generalizing h with
  | zero =>
    let f := insertMark B μ h []
    have hg : Global f := fun u x => natural_insert μ hn u [] x
    have he : f = h L := by
      have hh' := faces_insert hm (by omega) ht hb
      have hl := hb.2
      match L with
      | [] | _::_::_ => simp at hl
      | [_] => rwa [faces,faces,sub_zero] at hh'
    refine ⟨f,hg,?_,?_⟩
    · obtain ⟨g,hg',hg''⟩ := hh hd
      intro x _ hx
      rw [he,hg'',up_apply]
      exact fixed_rel (natural_fixed hg' _) hx
    · intro z hz S hw A b hl ha
      rw [read_row hm hp ht hz hw hl ha]
      have he := List.length_eq_zero_iff.mp hl
      subst A
      exact read_empty _ _ _ _
  | succ p ih =>
    have hn' := natural_insert μ hn
    obtain ⟨f,hf,hk,he⟩ := ih (by omega) (up_natural hn') (shifted_flat hm hp ht hv)
      (up_twice _) (fun _ => ⟨_,hn',rfl⟩)
    refine ⟨f,hf,hk,?_⟩
    intro z hz S hw A b hl ha
    cases A with
    | nil => simp at hl
    | cons a A =>
      rw [read_row hm hp ht hz hw hl ha,read_boundary hz hn']
      exact he z hz S hw A b (Nat.succ.inj hl) ha.1

theorem recover (hr : room B (d+1)) (hd : 0 < d) (hb : Full B 1 L) (ht : Config B d t) :
    ∃ f : Form G, Global f ∧ Kills (fixers B L) d f ∧ Represents B d t f := by
  obtain ⟨μ,hm⟩ := generic_eval hr
  obtain ⟨f,hf,hk,he⟩ := recover_row hm hd le_rfl hb (restrict_natural ht.inv)
    (restrict_flat ht) (scalar_up _ _) (fun h => False.elim (lt_irrefl _ h))
  refine ⟨f,hf,hk,?_⟩
  intro z hz S hw A b hl ha
  refine Eq.trans ?_ (he _ hz _ hw A b hl ha)
  refine read_congr (q := 0) (by rw [hl,zero_add];exact graded_le hz.1) hw ?_
  intro K hK _ _ _
  rw [restrict_at (show Full B (d+1) K from
    ⟨ready_good ha hK,by rw [pool_length hK,List.length_append,hl];rfl⟩)]

#print axioms shifted_flat
#print axioms read_row
#print axioms recover_row
#print axioms recover

end WeightProof.Frame
