import FrameSurjection

/-!
One extra dimension of exchanges suffices to extend fixed cocycles
modulo a fixed coboundary. This gives injectivity on homology.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V}

theorem spread_closed {f : Form G} (hf : Fixed (fixers B L) f)
    (hc : Closed d f) (hb : Base B 1 L) (K : List V) (hk : Full B 1 K) :
    Closed d (spread B L f K) := by
  intro x hx
  obtain ⟨a,rfl⟩ := hb.2 K hk
  have he := spread_at hf a (raw (shift a⁻¹ x))
  rw [show raw (shift a⁻¹ x) = shift a⁻¹ (raw x) from raw_send _ _,← shift_mul,
    inv_mul_cancel,shift_one] at he
  rw [he,← show raw (shift a⁻¹ x) = shift a⁻¹ (raw x) from raw_send _ _]
  exact hc _ (send_degree _ hx)

theorem erase_difference (hd : 0 < d) (hr : room B (d+1)) (hs : Exchanges B (d+1))
    (hn : Natural B g) (hc : ∀ K, Full B 1 K → Closed d (g K)) :
    Erases B 2 d (faces g) := by
  obtain ⟨A,hA,hT⟩ := hs 2 d (by decide) (by omega)
  have he : Closed d (faces g A) := by
    intro x hx
    rw [faces_at]
    exact faces_zero fun K hK hl => hc _ (sub_full hA.1 hK hl) x hx
  have hsk : Skew B 1 g := fun _ _ h => False.elim (by omega)
  obtain ⟨b,hb,hb',hi⟩ := integrate_swap hA (by decide) hT (natural_faces hn)
    (skew_faces hsk) he
  cases d with
  | zero => omega
  | succ q =>
    exact erase hr hs (by decide : 0 < 2) (by omega) (fun K _ => faces_sq g K)
      hb hb' hi

theorem unmarked {μ : (V → ℚ) →ₗ[ℚ] ℚ} (hm : Evaluates B (d+1) μ)
    (hn : Natural B g) (hf : ∀ L, Full B 2 L → ∀ x ∈ Degree G d, faces g L x = 0) :
    ∃ b : Form G, Global b ∧ ∀ L, Full B 1 L → ∀ x ∈ Degree G d, b x = g L x := by
  let c : Row G V := fun K => (g K).comp (portion d)
  have hc : Natural B c := by
    intro a K x
    unfold c
    rw [LinearMap.comp_apply,portion_shift,hn a K _,LinearMap.comp_apply]
  have he : Flat B 1 c := by
    intro K hK
    apply LinearMap.ext
    intro x
    rw [faces_at]
    change faces (fun J => g J (portion d x)) K = 0
    rw [← faces_at]
    exact hf _ hK _ (portion_mem d x)
  let b := insertMark B μ c
  refine ⟨b [],fun a x => natural_insert μ hc a [] x,?_⟩
  intro L hL x hx
  have ht : faces b L = c L := faces_insert hm (by omega : 1 ≤ d+1) he hL
  have hl := hL.2
  have eq : b [] = c L := by
    match L with
    | [] | _::_::_ => simp at hl
    | [_] => rwa [faces,faces,sub_zero] at ht
  rw [eq]
  exact congrArg (g L) (portion_eq hx)

theorem extend_fixed (hd : 0 < d) (hr : room B (d+1)) (hs : Exchanges B (d+1))
    (hb : Base B 1 L) {f : Form G} (hf : Fixed (fixers B L) f) (hc : Closed d f) :
    ∃ b c : Form G, Global b ∧ Closed d b ∧ Fixed (fixers B L) c ∧
      ∀ x ∈ Degree G d, b x = f x - c (raw x) := by
  let g := spread B L f
  have hn : Natural B g := spread_natural hf
  obtain ⟨t,ht,ht',hi⟩ := erase_difference hd hr hs hn (spread_closed hf hc hb)
  obtain ⟨μ,hμ⟩ := generic_eval hr
  let c := insertMark B μ t
  have hnc : Natural B c := natural_insert μ ht
  have hfl : ∀ K, Full B 2 K → ∀ x ∈ Degree G d, faces (adjust g c) K x = 0 := by
    intro K hK x hx
    rw [adjust_faces,show faces c K = t K from faces_insert hμ (by omega) ht' hK,
      hi K hK x hx,sub_self]
  obtain ⟨b,hb',he⟩ := unmarked hμ (natural_adjust hn hnc) hfl
  have eq (x) (hx : x ∈ Degree G d) : b x = f x - c L (raw x) := by
    have hh := spread_at hf 1 x
    rw [move_one,shift_one] at hh
    rw [he _ hb.1 x hx,adjust,LinearMap.sub_apply,LinearMap.comp_apply]
    exact congrArg (· - c L (raw x)) hh
  refine ⟨b,c L,hb',?_,natural_fixed hnc L,eq⟩
  intro x hx
  rw [eq _ (raw_degree hx),hc _ hx,raw_raw,map_zero,sub_zero]

#print axioms spread_closed
#print axioms erase_difference
#print axioms unmarked
#print axioms extend_fixed

end WeightProof.Frame
