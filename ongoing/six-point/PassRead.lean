import PassLine
import PassAccount

/-!
Transgression evaluates the loop product by its finite discrepancy.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Pass

variable {G P H J : Type} [Group G] [Group P] [Group H] [Group J]
    {π : G →* P} {d p q : ℕ}


variable {h g u c : Box G P} {b : Box P P}


variable {D : Copies π} {i j n : ℕ} {A : Set (Box G P)}

variable {ℓ : Hom π.ker d →ₗ[ℚ] ℚ}
variable {f : Form G} {w : Form P}

open WeightProof.Grid


structure Window (π : G →* P) (φ : J × H →* P) (a : J)
    (r s : H →* G) (T : G) : Prop where
  start : φ (a,1) = π T
  side : ∀ v, φ (1,v) = π (r v)
  turn : ∀ v, T * r v = s v * T

theorem window_lift (hs : Function.Surjective π)
    {φ : J × H →* P} {a : J} {r s : H →* G} {T : G} (hr : Window π φ a r s T)
    (ha : a ≠ 1) : ∃ A : J → G, A a = T ∧ A 1 = 1 ∧
      ∀ p : J × H, π (A p.1 * r p.2) = φ p := by
  let A (b : J) := if b = a then T else if b = 1 then 1 else Function.surjInv hs (φ (b,1))
  have he (b) : π (A b) = φ (b,1) := by
    unfold A
    split
    · subst b; exact hr.start.symm
    split
    · subst b;exact (map_one π).trans (map_one φ).symm
    exact Function.surjInv_eq hs _
  refine ⟨A,by simp [A],by simp [A,Ne.symm ha],?_⟩
  rintro ⟨b,v⟩
  rw [map_mul,he,← hr.side,← map_mul]
  simp

theorem window_ker {φ : J × H →* P} {a : J} {r s : H →* G} {T : G}
    (hr : Window π φ a r s T) : π.comp r = π.comp s := by
  refine MonoidHom.ext fun v => ?_
  have hw := congrArg π (hr.turn v)
  rw [map_mul,map_mul,← hr.start,← hr.side,← map_mul] at hw
  change π (r v) = π (s v)
  apply mul_right_cancel (b := φ (a,1))
  rw [← hw,← hr.side,← map_mul]
  simp

theorem window_read (hs : Function.Surjective π) (he : Residue π d ℓ f w)
    {φ : J × H →* P} {a : J} {r s : H →* G} {T : G}
    (hr : Window π φ a r s T) (ha : a ≠ 1) (x : Cycle H d) :
    bill (co_res he) (fwd (d+1) φ (cross (show 1+d=d+1 by omega) (loop a) (cl d x))) =
      f (push s x.val) - f (push r x.val) := by
  obtain ⟨A,hta,h1,hφ⟩ := window_lift hs hr ha
  have hm := slab_total (show 1+d=d+1 by omega) a (graded_le x.prop.1)
  have hv : slab A r (d+1) (edge a) x.val ∈ Degree G (d+1) := send_degree _ (back_degree hm)
  have hw := he.edge _ hv
  have hp : push φ (back (d+1) (rect (edge a) x.val)) =
      push π (slab A r (d+1) (edge a) x.val) := by
    rw [slab_eq]
    change send φ _ = send π _
    rw [send_send,show (π ∘ (fun p : J × H => A p.1 * r p.2)) = φ from funext hφ]
  have hq := gap_closed he (window_ker hr).symm
  have hy := global_boundary hq.fixed hq.closed (alone_cycle x.prop)
  rw [map_sub,global_N hq.fixed,sub_eq_zero] at hy
  rw [loop,cross_cl,bill_fwd]
  change w (push φ (N (back (d+1) (rect (edge a) x.val)))) = _
  rw [← N_push,global_N he.basic,hp,hw,slab_boundary he.top,hta,h1]
  have hL : send (fun v => T * r v) (alone d x.val) = shift T (push s (alone d x.val)) := by
    change _ = send (· * T) (send s _)
    rw [send_send,show (fun v => T * r v) = (· * T) ∘ s from funext hr.turn]
  rw [hL,he.top,show (fun v => (1:G) * r v) = r from funext (fun _ => one_mul _)]
  exact hy.symm

#print axioms window_lift
#print axioms window_ker
#print axioms window_read

end WeightProof.Pass
