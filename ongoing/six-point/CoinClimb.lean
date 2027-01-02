import CoinBottom

/-!
Transfer the homogeneous power calculation down the marks one step at a time.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


variable {ι : M →* G}

variable {f g : RowForm G M} {K : List G} {L : List M}

omit [CommGroup G] in
theorem normal_sub (hf : Normal f) (hg : Normal g) : Normal (f-g) := by
  intro K L hl
  rw [Pi.sub_apply,Pi.sub_apply,hf _ _ hl,hg _ _ hl,sub_zero]

omit [CommGroup G] [CommMonoid M] in
theorem shape_sub (hf : Shape f j p) (hg : Shape g j p) : Shape (f-g) j p := by
  exact ⟨fun K hk => by rw [Pi.sub_apply,hf.1 _ hk,hg.1 _ hk,sub_zero],
         fun K L hl => by rw [Pi.sub_apply,Pi.sub_apply,hf.2 _ _ hl,hg.2 _ _ hl,sub_zero]⟩

theorem solve_step (ht : Fraction ι) (h1 : faces f = 0) (h2 : step ι f = 0)
    (hs : Shape f (j+1) (p+1)) (hn : Normal f) (_hd : j+(p+1)=d)
    (ih : ∀ a : RowForm G M, faces a = 0 → step ι a = 0 →
      Shape a (j+1+1) p → Normal a →
      ∃ b, Normal b ∧ Shape b (j+1) p ∧ step ι b = 0 ∧ faces b = flaw d a) :
    ∃ c, Normal c ∧ Shape c j p ∧ faces (step ι c) = flaw d f := by
  obtain ⟨k,he,hk,hm⟩ := step_solve ht h2 hs hn
  obtain ⟨b,hb,hb',hc,hg⟩ :=
    ih (faces k) (funext (faces_sq k)) (by rw [step_faces,he,h1])
      (face_shape hk) (face_normal hm)
  have hh : faces (flaw d k - b) = 0 := by
    change faces (fun J => flaw d k J - b J) = 0
    ext K : 1
    rw [faces_sub,← Pi.sub_apply (faces (flaw d k)) (faces b) K,flaw_faces,hg,sub_self]
  refine ⟨peel (flaw d k - b),peel_normal (normal_sub (flaw_normal d hm) hb),
    peel_shape (shape_sub (flaw_shape d hk) hb'),?_⟩
  rw [← step_faces,peel_closed hh,step_sub,hc,sub_zero,flaw_step,he]

theorem solve_mark (ht : Fraction ι) (h1 : faces f = 0) (h2 : step ι f = 0)
    (hs : Shape f (j+1) p) (hn : Normal f) (hd : j+p=d) :
    ∃ b, Normal b ∧ Shape b j p ∧ step ι b = 0 ∧ faces b = flaw d f := by
  induction p generalizing j f with
  | zero =>
    rw [Nat.add_zero] at hd
    subst d
    exact base_scale ht h1 h2 hs
  | succ p ih =>
    obtain ⟨c,hc,hs',he⟩ := solve_step ht h1 h2 hs hn hd
      (fun a h h' ha hna => ih h h' ha hna (by omega))
    exact ⟨step ι c,step_normal ι hc,step_shape ι hs',step_step ι c,he⟩

theorem first_mark (ht : Fraction ι) (h1 : faces f = 0) (h2 : step ι f = 0)
    (hs : Shape f 1 (p+1)) (hn : Normal f) :
    ∃ c, Normal c ∧ Shape c 0 p ∧ faces (step ι c) = flaw (p+1) f :=
  solve_step ht h1 h2 hs hn (by omega)
    fun _ h h' ha hna => solve_mark ht h h' ha hna (by omega)

#print axioms normal_sub
#print axioms shape_sub
#print axioms solve_step
#print axioms solve_mark
#print axioms first_mark

end WeightProof.LinearBar
