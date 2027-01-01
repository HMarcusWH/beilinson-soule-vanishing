import Range
import Diagonal

/-!
Right equivariance is needed only for translations used in normalizing
the raw boundary. Prescribe the map on the finitely many exterior
labels and extend it on the other cosets by choosing representatives.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination PolyRep
open scoped Classical

namespace WeightProof.Retraction

variable {G H : Type} [Group G] [Group H] {d : ℕ} {L J : G →* H}
  {z : Chain G} {b : Chain H} {c : ℤ}

def Heads (U : Subgroup H) (b : Chain H) : Prop :=
  ∀ s ∈ (raw b).support, s.head ∈ U

/-- Assign L(x) to J(x) on the input labels, including 1. Within one
left coset of the padded group the assignments must agree by translation. -/
def Consistent (L J : G →* H) (z : Chain G) : Prop :=
  ∀ x ∈ insert 1 (labels z), ∀ y ∈ insert 1 (labels z),
    (L x)⁻¹ * L y ∈ J.range → (L x)⁻¹ * L y = J (x⁻¹ * y)

private theorem retract (h : Consistent L J z) :
    ∃ r : H → H, (∀ x, r x ∈ J.range) ∧ (∀ x, r (J x) = J x) ∧
      (∀ x ∈ labels z, r (L x) = J x) ∧
      ∀ x a, a ∈ J.range → r (x * a) = r x * a := by
  let T (x : H) : Set H := {u | u * x ∈ J.range}
  let I := insert (1 : G) (labels z)
  have ex (S : Set H) : ∃ k : H, ∀ t, S = T t → k ∈ S ∧
      ∀ g ∈ I, (L g)⁻¹ ∈ S → k = J g * (L g)⁻¹ := by
    by_cases hs : ∃ x ∈ I, (L x)⁻¹ ∈ S
    · obtain ⟨x, hx, ht⟩ := hs
      refine ⟨J x * (L x)⁻¹, ?_⟩
      rintro t rfl
      constructor
      · change J x * (L x)⁻¹ * t ∈ J.range
        rw [mul_assoc]
        exact J.range.mul_mem ⟨x, rfl⟩ ht
      · intro y hy hu
        have hr := J.range.mul_mem (show (L x)⁻¹ * t ∈ J.range from ht)
          (J.range.inv_mem (show (L y)⁻¹ * t ∈ J.range from hu))
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right] at hr
        have e := h x hx y hy hr
        rw [map_mul, map_inv] at e
        apply mul_right_cancel (b := L y)
        rw [mul_assoc, e, mul_inv_cancel_left, inv_mul_cancel_right]
    · by_cases ne : S.Nonempty
      · exact ⟨ne.choose, fun _ _ => ⟨ne.choose_spec, fun x hx ht => (hs ⟨x,hx,ht⟩).elim⟩⟩
      refine ⟨1, ?_⟩
      rintro t rfl
      exact (ne ⟨t⁻¹, show t⁻¹ * t ∈ J.range by simp⟩).elim
  choose k hk using ex
  let r (x : H) := k (T x) * x
  have he (x a : H) (ha : a ∈ J.range) : r (x*a) = r x * a := by
    have e : T (x*a) = T x := by
      ext t
      change t * (x*a) ∈ J.range ↔ t*x ∈ J.range
      rw [← mul_assoc]
      exact J.range.mul_mem_cancel_right ha
    unfold r
    rw [e, mul_assoc]
  have hl (g : G) (hg : g ∈ I) : r (L g) = J g := by
    have hmem : (L g)⁻¹ ∈ T (L g) := show (L g)⁻¹ * L g ∈ J.range by simp
    unfold r
    rw [(hk _ (L g) rfl).2 g hg hmem, inv_mul_cancel_right]
  refine ⟨r, fun x => (hk _ x rfl).1, ?_, fun x hx => hl x (Finset.mem_insert_of_mem hx), he⟩
  have hr := hl 1 (Finset.mem_insert_self ..)
  rw [map_one, map_one] at hr
  intro x
  simpa only [one_mul, hr] using he 1 (J x) ⟨x, rfl⟩


private theorem on_faces {r : H → H} {U : Subgroup H} (hh : Heads U b)
    (he : ∀ x a, a ∈ U → r (x * a) = r x * a) :
    bd (send r b) = N (send r (bd b)) := by
  rw [bd_eq, raw_send, bd_eq, expand (raw b)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : r ∘ (· * s.head⁻¹) = (· * s.head⁻¹) ∘ r :=
    funext fun x => he _ _ (U.inv_mem (hh s hs))
  rw [N_one, core, tag, ← send_one, send_send, h, ← send_send, N_send]

private theorem on_labels {r : H → H}
    (hr : ∀ x ∈ labels z, r (L x) = J x) :
    send r (push L z) = push J z := by
  rw [expand z]
  simp only [map_sum, map_smul, push_one, send_one]
  refine Finset.sum_congr rfl fun s hs => ?_
  have he (t : Slat G) (ht : entries t ⊆ entries s) : (t.map L).map r = t.map J := by
    induction t with
    | tip x =>
      exact congrArg Slat.tip (hr x (Finset.mem_biUnion.mpr
        ⟨s, hs, ht (by simp [entries])⟩))
    | add x t ih =>
      have hx := hr x (Finset.mem_biUnion.mpr ⟨s, hs, ht (by simp [entries])⟩)
      simp only [Slat.map, hx, ih (fun y hy => ht (Finset.mem_insert_of_mem hy))]
  rw [he s (Finset.Subset.refl _)]

/-- Use only as many terms as the exterior witness itself. The retraction
is a map of sets and needs no compatibility with multiplication outside
the translations used by the surviving raw faces. -/
theorem aligned (hj : Function.Injective J) (hc : c ≠ 1)
    (hz : z ∈ Graded G d) (hb : b ∈ Graded H (d+1))
    (e : bd b = push L z - (c : ℚ) • push J z)
    (hh : Heads J.range b) (h : Consistent L J z) :
    Filled d b.support.card z := by
  obtain ⟨r, hr, hJ, hL, he⟩ := retract h
  obtain ⟨g, hg⟩ := hj.exists_leftInverse
  let v := N (send g (send r b))
  have hv : v ∈ Graded G (d+1) := N_graded (send_degree _ (send_degree _ (graded_le hb)))
  have cv : v.support.card ≤ b.support.card := (Cone.map_bound core _).trans
    ((Cone.map_bound (Slat.map g) _).trans (Cone.map_bound (Slat.map r) b))
  have fix : J ∘ g ∘ r = r := by
    funext x
    obtain ⟨t, ht⟩ := hr x
    simp only [Function.comp_apply, ← ht, hg t]
  have ev : bd v = (1 - (c : ℚ)) • z := by
    apply push_inj J g hg
    rw [← bd_push, map_smul]
    unfold v
    rw [← N_push, bd_N]
    change bd (send J (send g (send r b))) = _
    rw [send_send g r, send_send, fix, on_faces hh he, e, map_sub, map_smul,
      on_labels hL, on_labels (L := J) (J := J) (fun x _ => hJ x), map_sub, map_smul,
      N_eq (push_graded J hz), sub_smul, one_smul]
  have ne : (1 - (c : ℚ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hc)
  exact ⟨(1 - (c : ℚ))⁻¹ • v, (Graded ..).smul_mem _ hv, by rw [map_smul, ev,
    inv_smul_smul₀ ne], (Finset.card_le_card Finsupp.support_smul).trans cv⟩

/-- At the zero coefficient only the heads of noncancelled raw faces
need to lie in the exterior subgroup. Other vertices are unrestricted. -/
theorem image_heads (L : G →* H) [Fintype L.ker] {k : ℕ}
    (hk : Fintype.card L.ker ≤ k) (hz : z ∈ Cycle G d) (hb : b ∈ Graded H (d+1))
    (e : bd b = push L z) (hh : Heads L.range b) :
    Filled d ((z.support.card + b.support.card * (d+2)) * KernelPrism.price k d +
      b.support.card) z := by
  have hc : Consistent L L z := by
    intro x _ y _ _
    rw [map_mul, map_inv]
  obtain ⟨r, hr, hfix, hL, he⟩ := retract hc
  let v := send r b
  have hv : v ∈ Graded H (d+1) := by
    have h1 := hfix 1
    rw [map_one] at h1
    exact send_graded _ h1 hb
  have ev : bd v = push L z := by
    rw [show v = send r b from rfl, on_faces hh he, e, on_labels hL, N_eq (push_graded _ hz.1)]
  have hi : ∀ x ∈ labels v, x ∈ L.range := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (show s ∈ (b.mapDomain (Slat.map r)).support from hs))
    rw [SixPoint.Diagonal.entries_map] at hxs
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxs
    exact hr u
  obtain ⟨w, hw, ew, cw⟩ := KernelPrism.lift_fill L k hk hz hv ev hi
  have cv : v.support.card ≤ b.support.card := Cone.map_bound (Slat.map r) b
  exact ⟨w, hw, ew, cw.trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ cv) _)) cv)⟩

#print axioms aligned
#print axioms image_heads

end WeightProof.Retraction
