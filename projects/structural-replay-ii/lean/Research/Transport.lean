module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Homology

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace BeilinsonSoule.Transport

/-!
Right homogeneous chains, as in RegImage. A finite invariant
linear combination of translates can replace one conjugator.
The source and target groups can both be infinite.
-/

variable {G H : Type} [Group G] [Group H] {d : ℕ}

omit [Group G] [Group H] in
theorem prism_change (f g k : G → H) (p : G → G) (q : H → H)
    (hf : ∀ a, f (p a) = q (f a)) (hg : ∀ a, g (p a) = q (k a)) (x : Chain G) :
    prism f g (send p x) = send q (prism f k x) := by
  have hs (y) : send g (send p y) = send q (send k y) := by
    rw [send_send, send_send, show g ∘ p = q ∘ k from funext hg]
  have h (s) : prism f g (send p (one s)) = send q (prism f k (one s)) := by
    induction s with
    | tip v => rw [send_one, Slat.map, prism_tip, prism_tip, send_cone, send_one, Slat.map, hf, hg]
    | add v s ih =>
      rw [← cone_one, prism_cone, send_cone p, prism_cone, ih, hf,
        send_cone q, map_sub (send q), ← send_cone, hs]
  rw [expand x]
  simp only [map_sum, map_smul, h]

variable {ι : Type} [Fintype ι] (f g : G →* H) (b : ι → H) (w : ι → ℚ)

def average : Chain G →ₗ[ℚ] Chain H :=
  ∑ i, w i • prism f ((· * b i) ∘ g)

theorem average_apply (z : Chain G) :
    average f g b w z = ∑ i, w i • prism f ((· * b i) ∘ g) z := by
  simp only [average, LinearMap.sum_apply, LinearMap.smul_apply]

theorem average_degree {z : Chain G} (h : z ∈ Degree G d) :
    average f g b w z ∈ Degree H (d+1) := by
  rw [average_apply]
  exact (Degree H (d+1)).sum_mem fun i _ =>
    (Degree H (d+1)).smul_mem _ (prism_mem _ _ h)

theorem average_boundary (z : Chain G) :
    N (raw (average f g b w z)) =
    (∑ i, w i) • (N (push g z) - N (push f z)) - N (average f g b w (raw z)) := by
  have hs (y : Chain H) : (∑ i, w i) • y = ∑ i, w i • y :=
    map_sum (LinearMap.toSpanSingleton ℚ (Chain H) y) w Finset.univ
  simp only [average_apply,map_sum,map_smul,prism_boundary,map_sub,← send_send,N_send,
    smul_sub,Finset.sum_sub_distrib,hs]
  rfl

theorem average_equivariant (e : G → Equiv.Perm ι)
    (h : ∀ a i, g a * b i = b (e a i) * f a) (hw : ∀ a i, w (e a i) = w i)
    (a : G) (z : Chain G) :
    average f g b w (send (· * a) z) = send (· * f a) (average f g b w z) := by
  simp only [average_apply, map_sum, map_smul]
  refine Eq.trans ?_ (Equiv.sum_comp (e a)
    (fun i => w i • send (· * f a) (prism f ((· * b i) ∘ g) z)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw]
  refine congrArg (fun y : Chain H => w i • y) (prism_change _ _ _ _ _
    (fun v => map_mul f v a) (fun v => ?_) z)
  change g (v * a) * b i = g v * b (e a i) * f a
  rw [map_mul,mul_assoc,mul_assoc,h]

theorem weighted_transport (e : G → Equiv.Perm ι)
    (h : ∀ a i, g a * b i = b (e a i) * f a) (hw : ∀ a i, w (e a i) = w i)
    (hu : ∑ i, w i = 1) (d : ℕ) :
    fwd d f = fwd d g := by
  have desc := through_N (average f g b w)
    (fun a => ⟨f a, average_equivariant f g b w e h hw a⟩)
  refine LinearMap.ext fun x => ?_
  obtain ⟨z,rfl⟩ := cl_surj d x
  symm
  rw [fwd_cl,fwd_cl,← sub_eq_zero,← map_sub,cl_zero]
  refine ⟨_,N_graded (average_degree f g b w (graded_le z.prop.1)),?_⟩
  have hz : N (raw z.val) = 0 := by rw [← bd_eq]; exact z.prop.2
  rw [bd_N,bd_eq,average_boundary,hu,one_smul,← desc,hz,map_zero,map_zero,
    sub_zero,N_push,N_push,N_eq z.prop.1]
  rfl

theorem finite_transport [Nonempty ι] (e : G → Equiv.Perm ι)
    (h : ∀ a i, g a * b i = b (e a i) * f a) (d : ℕ) :
    fwd d f = fwd d g := by
  apply weighted_transport f g b (fun _ => (Fintype.card ι : ℚ)⁻¹) e h (by intros; rfl) _ d
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ,smul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end BeilinsonSoule.Transport
