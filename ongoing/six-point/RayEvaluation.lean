import PaintSingle
import RayRepeat

/-!
A direct test using one arbitrary point and only the original bar support. Every bar simplex contributes at most one projective simplex.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}

variable {A : Label F} {L : List (Label F)} {S : Finset (SGroup F 2)} {t : List (Label F) → ℚ}

variable {x : Cycle (SGroup F 2) d}

def pairAtPoint (A : Label F) (t : List (Label F) → ℚ) (z : Chain (SGroup F 2)) :=
  ∑ s ∈ z.support, z s * t (trail (plane F) A s [])

theorem same_read (A : Label F) (L : List (Label F)) (h : Row (SGroup F 2) (Label F)) :
    reading (repeated F) A L h = reading (plane F) A L h := by
  induction L generalizing h with
  | nil => rfl
  | cons a L ih => rw [reading,ih];rfl

theorem same_evaluation (A : Label F) (L : List (Label F)) (t : List (Label F) → ℚ)
    (z : Chain (SGroup F 2)) :
    evaluate (repeated F) A L t z = evaluate (plane F) A L t z := by
  rw [evaluate,same_read];rfl

theorem point_read (hd : 0 < d) (ht : Config (plane F) d t) (ha : Point A)
    {C : Label F} (hw : Within S x.val) (hl : L.length = d)
    (hr : Ready (plane F) S (L ++ [C])) :
    pairAtPoint A t x.val = evaluate (plane F) C L t x.val := by
  have hb : Full (repeated F) 1 [A] :=
    ⟨fun _ h => by rw [List.mem_singleton] at h; exact h.symm ▸ ha,rfl⟩
  have hh := choice_independent (repeated_room F _) hd hb (repeated_config ht) x.property
    hw (show (List.replicate d A).length = d from List.length_replicate) (constant_ready ha S d)
    hw hl (repeat_ready hr)
  rwa [same_evaluation,same_evaluation,evaluate_single ht.sign _ _ (graded_le x.property.1)] at hh

def Clear (A : Label F) (x : Cycle (SGroup F 2) d) : Prop :=
  ∀ t, Config (plane F) d t → pairAtPoint A t x.val = 0

theorem point_exact [Infinite F] (hd : 2 ≤ d) (ha : Point A) (x : Cycle (SGroup F 2) d) :
    Clear A x ↔ cl d x ∈ LinearMap.range (fwd d (upper F).subtype) := by
  obtain ⟨S,L,C,hw,hl,hr⟩ := choices (plane_room F d) x.val
  rw [← plane_exact (x := x) hd hw hl hr]
  exact ⟨fun hh t ht => (point_read (x := x) (by omega) ht ha hw hl hr).symm.trans (hh t ht),
    fun hh t ht => (point_read (x := x) (by omega) ht ha hw hl hr).trans (hh t ht)⟩

theorem point_kills [Infinite F] (hd : 4 ≤ d) (ha : Point A) (hc : Clear A x) :
    detect 2 (SGroup F 2).subtype (cl d x) = 0 := by
  obtain ⟨y,hy⟩ := (point_exact (by omega) ha x).mp hc
  rw [← hy,upper_zero hd]

theorem point_fills [Infinite F] (hd : 4 ≤ d) (ha : Point A) (hc : Clear A x) :
    (Newton.result 2 x).val ∈ Boundary _ d :=
  (Newton.result_iff (by omega) (by decide) 2 x).mpr (point_kills hd ha hc)

theorem point_persists [Infinite F] (hd : 4 ≤ d)
    (hx : detect 2 (SGroup F 2).subtype (cl d x) ≠ 0) :
    ∃ t, Config (plane F) d t ∧ ∀ A, Point A → pairAtPoint A t x.val = 1 := by
  obtain ⟨t,ht,he⟩ := survive hd hx
  obtain ⟨S,L,C,hw,hl,hr⟩ := choices (plane_room F d) x.val
  exact ⟨t,ht,fun A ha => (point_read (x := x) (by omega) ht ha hw hl hr).trans
    (he S hw L C hl hr)⟩

#print axioms same_read
#print axioms same_evaluation
#print axioms point_read
#print axioms point_exact
#print axioms point_kills
#print axioms point_fills
#print axioms point_persists

end WeightProof.Rays
