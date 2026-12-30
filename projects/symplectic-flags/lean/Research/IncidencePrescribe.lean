module

public import Research.IncidenceLines

/-!
A single input at one point prescribes independently many differences
of completion maps. The line maps have an arbitrary linear target.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.Lines

open Finset
open scoped Classical

variable {ι k : Type} [Field k] [Infinite k]
variable {D M N : Type} [Field D] [AddCommGroup M] [Module D M]
    [AddCommGroup N] [Module D N]
variable (L : Option k → M →ₗ[D] N)

def AffineAction : Prop :=
  ∀ c : k, c ≠ 0 → ∀ t : k, ∀ v : M, ∃ w : M,
    L none w = L none v ∧ ∀ u : k, L (some u) w = L (some (c*u-t)) v

/-- Collapse all finite test points to zero while keeping infinity.
The same input does both. -/
theorem collapse (h : AffineAction L) (I : Finset k) (hi : I.Nonempty) (v : M) :
    ∃ w, L none w = L none v ∧ ∀ i ∈ I, L (some i) w = L (some 0) v := by
  classical
  obtain ⟨b,hb⟩ := good_exists k I
  let J := I.powerset.erase ∅
  have act : ∀ s ∈ J, ∃ w : M, L none w = L none v ∧
      ∀ i, L (some i) w = L (some (move b id s i)) v := by
    intro s hs
    obtain ⟨ne,hs⟩ := mem_erase.mp hs
    obtain ⟨w,hn,hw⟩ := h _ (hb s hs (nonempty_iff_ne_empty.mpr ne))
      (∑ j ∈ s, b j * j) v
    exact ⟨w,hn,fun i => by rw [affine]; exact hw i⟩
  have act' : ∀ s : Finset k, ∃ w : M, s ∈ J →
      L none w = L none v ∧ ∀ i, L (some i) w = L (some (move b id s i)) v := by
    intro s
    by_cases hs : s ∈ J
    · obtain ⟨w,hw⟩ := act s hs
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => False.elim (hs h)⟩
  choose z hz using act'
  let w := -∑ s ∈ J, ((-1 : D)^s.card) • z s
  have each (f : M →ₗ[D] N) (g : k → N) (i : k) (e : i ∈ I)
      (hg : ∀ s ∈ J, f (z s) = g (move b id s i)) : f w = g 0 := by
    have hh := cancel (D:=D) I e b id g
    change (∑ s ∈ I.powerset, (-1 : D)^s.card • g (move b id s i)) = 0 at hh
    rw [← sum_erase_add _ _ (show ∅ ∈ I.powerset by simp)] at hh
    have en : move b id ∅ i = 0 := by simp [move]
    rw [card_empty,pow_zero,one_smul,en] at hh
    dsimp only [w]
    rw [map_neg,map_sum,eq_neg_of_add_eq_zero_right hh]
    congr 1
    exact sum_congr rfl fun s hs => by rw [map_smul,hg s hs]
  obtain ⟨i,ei⟩ := hi
  refine ⟨w,each (L none) (fun _ => L none v) i ei (fun s hs => (hz s hs).1),?_⟩
  intro j hj
  exact each (L (some j)) (fun u => L (some u) v) j hj (fun s hs => (hz s hs).2 j)

/-- Closure under a change of pole. -/
def Charts : Prop :=
  ∀ pole : Option k, ∃ c : Option k → Option k, c pole = none ∧
    (∀ x, x ≠ pole → ∃ t, c x = some t) ∧
    ∀ v, ∃ w, ∀ x, L x w = L (c x) v

theorem isolate (h : AffineAction L) (ch : Charts L)
    (J : Finset (Option k)) (hj : J.Nonempty) (pole : Option k) (hp : pole ∉ J)
    (v : M) :
    ∃ w, L pole w = L none v ∧ ∀ x ∈ J, L x w = L (some 0) v := by
  classical
  obtain ⟨c,hc,fin,coord⟩ := ch pole
  let f := fun x => (c x).getD 0
  obtain ⟨z,hn,hz⟩ := collapse L h (J.image f) (hj.image f) v
  obtain ⟨w,hw⟩ := coord z
  refine ⟨w,by rw [hw,hc,hn],?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := fin x (by rintro rfl; exact hp hx)
  rw [hw,hu]
  exact hz u (mem_image.mpr ⟨x,hx,by simp [f,hu]⟩)

/-- An arbitrary list of target differences can use ONE common input.
No independence or nonzero assumption on the targets. -/
theorem simultaneous (h : AffineAction L) (ch : Charts L)
    (I : Finset (Option k)) (base : Option k) (hb : base ∉ I)
    (v : Option k → M) :
    ∃ w, ∀ i ∈ I, L i w - L base w = L none (v i) - L (some 0) (v i) := by
  classical
  have isol : ∀ i, ∃ w, i ∈ I → L i w = L none (v i) ∧
      ∀ x ∈ insert base (I.erase i), L x w = L (some 0) (v i) := by
    intro i
    by_cases hi : i ∈ I
    · have hne : i ≠ base := fun e => hb (e ▸ hi)
      obtain ⟨w,hw⟩ := isolate L h ch (insert base (I.erase i)) (by simp) i
        (by simp [hne]) (v i)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun e => False.elim (hi e)⟩
  choose w hw using isol
  refine ⟨∑ j ∈ I, w j,?_⟩
  intro i hi
  rw [map_sum,map_sum,← sum_sub_distrib,sum_eq_single_of_mem i hi]
  · rw [(hw i hi).1,(hw i hi).2 base (mem_insert_self _ _)]
  · intro j hj hji
    rw [(hw j hj).2 base (mem_insert_self _ _),
      (hw j hj).2 i (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hji,hi⟩)),sub_self]

end BeilinsonSoule.Lines
