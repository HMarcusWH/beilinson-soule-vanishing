import Overlap

/-!
Project the exterior witness to the range of the first map. A finite
kernel allows a quantitative lift of the residual cycle. On the part
coming from the intersection, a character with an inverse there recovers
the remaining chain. No division by the exterior coefficient is needed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination
open scoped Classical

namespace WeightProof.DualOverlap

variable {G H T : Type} [Group G] [Group H] [Group T]
    {L J : G →* H} {d m k : ℕ} {c : ℤ} {z : Chain G} {b : Chain H}

private theorem transfer (φ : T →* G) (hi : Function.Injective (L.comp φ))
    (ho : ∀ g, L g ∈ J.range → L g ∈ (L.comp φ).range)
    (hz : z ∈ Cycle G d) (hs : z.support.card ≤ m)
    (rep : Overlap.Represented L d m b)
    (eb : bd b = push L z - (c : ℚ) • push J z) :
    ∃ y ∈ Cycle T d, y.support.card ≤ m ∧
      ∃ w ∈ Graded H (d+1), w.support.card ≤ m ∧
      (∀ a ∈ labels w, a ∈ L.range) ∧ bd w = push L (z - push φ y) := by
  obtain ⟨x, hx, ex, sx, hh⟩ := rep
  let i := L.range.subtype
  obtain ⟨r, hr, he, hp⟩ := Overlap.project J i L.range.subtype_injective
  have hh' : Retraction.Heads i.range x := fun s hs' => ⟨⟨s.head, hh s hs'⟩, rfl⟩
  have left : (i : L.range → H) ∘ r ∘ L = L := by
    funext g
    exact congrArg i (hr ⟨L g, g, rfl⟩)
  have exf (g : G) : ∃ t, (L.comp φ) t = i (r (J g)) := by
    obtain ⟨a, ha⟩ := (r (J g)).property
    change L a = i (r (J g)) at ha
    rw [← ha]
    exact ho a (ha.symm ▸ hp g)
  choose f hf using exf
  have right : (i : L.range → H) ∘ r ∘ J = (L.comp φ) ∘ f :=
    funext fun g => (hf g).symm
  let y := (c : ℚ) • N (send f z)
  let v := N (send r x)
  let w := push i v
  have hv : v ∈ Graded L.range (d+1) := N_graded (send_degree _ hx)
  have sw : w.support.card ≤ m := (AbelianGrowth.push_cost i v).trans
    ((Cone.map_bound core _).trans ((Cone.map_bound (Slat.map r) x).trans sx))
  have hl : ∀ a ∈ labels w, a ∈ L.range := by
    intro a ha
    obtain ⟨s, hs', hsa⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (show s ∈ (v.mapDomain (Slat.map i)).support from hs'))
    rw [SixPoint.Diagonal.entries_map] at hsa
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hsa
    exact u.property
  have ew : bd w = push L z - push (L.comp φ) y := by
    have eq : bd x = bd b := by rw [← ex, bd_N]
    unfold w v y
    rw [bd_push, Overlap.commutes he hh', eq, eb, ← N_push, map_smul, ← N_push]
    simp only [map_sub, map_smul]
    change N (send i (send r (send L z))) - (c : ℚ) • N (send i (send r (send J z))) =
      push L z - (c : ℚ) • N (send (L.comp φ) (send f z))
    rw [send_send r L, send_send r J, send_send, send_send, send_send, left, right]
    rw [show send L z = push L z from rfl, N_eq (push_graded L hz.1)]
  have cy : y ∈ Cycle T d := by
    refine ⟨(Graded ..).smul_mem _ (N_graded (send_degree _ (graded_le hz.1))), ?_⟩
    apply LinearMap.mem_ker.mpr
    obtain ⟨g, hg⟩ := hi.exists_leftInverse
    apply push_inj (L.comp φ) g hg
    have e := congrArg bd ew
    rw [bd_bd, map_sub, bd_push, hz.2, map_zero, bd_push, zero_sub, eq_comm, neg_eq_zero] at e
    rw [e, map_zero]
  have sy : y.support.card ≤ m := (Finset.card_le_card Finsupp.support_smul).trans
    ((Cone.map_bound core _).trans ((Cone.map_bound (Slat.map f) z).trans hs))
  exact ⟨y, cy, sy, w, push_graded _ hv, sw, hl, by rw [ew, map_sub, push_push]⟩

private def price (d m k : ℕ) :=
  (m + m + m * (d+2)) * KernelPrism.price k d + m

private theorem residual (φ : T →* G) (hi : Function.Injective (L.comp φ))
    (ho : ∀ g, L g ∈ J.range → L g ∈ (L.comp φ).range)
    [Fintype L.ker] (hk : Fintype.card L.ker ≤ k)
    (hz : z ∈ Cycle G d) (hs : z.support.card ≤ m)
    (rep : Overlap.Represented L d m b)
    (eb : bd b = push L z - (c : ℚ) • push J z) :
    ∃ y : Chain T, Filled d (price d m k) (z - push φ y) := by
  obtain ⟨y, cy, sy, w, hw, sw, hl, ew⟩ := transfer φ hi ho hz hs rep eb
  have hc : z - push φ y ∈ Cycle G d := (Cycle G d).sub_mem hz (push_cycle φ cy)
  obtain ⟨v, hv, ev, sv⟩ := KernelPrism.lift_fill L k hk hc hw ew hl
  have sr : (z - push φ y).support.card ≤ m + m :=
    (Cone.sub_bound ..).trans (Nat.add_le_add hs ((AbelianGrowth.push_cost φ y).trans sy))
  exact ⟨y, v, hv, ev, sv.trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add sr (Nat.mul_le_mul_right _ sw))) sw)⟩

private theorem recover {A : Type} [CommGroup A] (φ : T →* G) (χ : G →* A)
    (hu : Function.Bijective (χ.comp φ)) {y : Chain T} {U B : ℕ}
    (hv : Filled d U (z - push φ y)) (hp : Filled d B (push χ z)) :
    Filled d (U + (B+U)) z := by
  let e := MulEquiv.ofBijective (χ.comp φ) hu
  let q := φ.comp e.symm.toMonoidHom
  have hq : q.comp (χ.comp φ) = φ := by
    ext t
    change φ (e.symm (e t)) = φ t
    rw [e.symm_apply_apply]
  obtain ⟨v, hv, ev, sv⟩ := hv
  obtain ⟨p, hp, ep, sp⟩ := hp
  have h : p - push χ v ∈ Graded A (d+1) := (Graded ..).sub_mem hp (push_graded χ hv)
  have ss : (p - push χ v).support.card ≤ B+U :=
    (Cone.sub_bound ..).trans (Nat.add_le_add sp ((AbelianGrowth.push_cost χ v).trans sv))
  refine ⟨v + push q (p - push χ v), add_mem hv (push_graded q h), ?_, ?_⟩
  · rw [map_add, ev, bd_push, map_sub, ep, bd_push, ev, map_sub (push χ), sub_sub_cancel,
      push_push χ φ, push_push, hq, sub_add_cancel]
  exact (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add sv ((AbelianGrowth.push_cost q _).trans ss)))

/-- Uniform for all coefficients, including zero. Only surviving face
heads of a bounded representative of the exterior witness have to belong
to the first image. Neither map is required to be injective on G. -/
theorem uniform (d m k : ℕ) (hd : 2 ≤ d) :
    ∃ B, ∀ (G H T A : Type) [Group G] [Group H] [Group T] [CommGroup A]
      (L J : G →* H) (φ : T →* G) (χ : G →* A),
      Function.Bijective (χ.comp φ) → Function.Injective (L.comp φ) →
      (∀ g, L g ∈ J.range → L g ∈ (L.comp φ).range) →
      ∀ [Fintype L.ker], Fintype.card L.ker ≤ k → ∀ (c : ℤ) z a b,
      Witness d L J c z a b → z.support.card ≤ m → a.support.card ≤ m →
      Overlap.Represented L d m b → Filled d B z := by
  obtain ⟨B, hB⟩ := AbelianGrowth.uniform d m hd
  refine ⟨price d m k + (B + price d m k), ?_⟩
  intro G H T A g h t inst L J φ χ hu hi ho fin hk c z a b ht sz sa rep
  have hz : z ∈ Cycle _ d := ⟨ht.1, ht.2.2.2.1⟩
  obtain ⟨y, hv⟩ := residual φ hi ho hk hz sz rep ht.2.2.2.2.2
  apply recover φ χ hu hv
  have ea : bd a = AbelianGrowth.reduced G z := ht.2.2.2.2.1
  have e : bd (push (χ.prodMap χ) a) = AbelianGrowth.reduced A (push χ z) := by
    rw [bd_push, ea, AbelianGrowth.push_reduced]
  exact hB A _ _ (push_cycle χ hz) (push_graded _ ht.2.1) e
    ((AbelianGrowth.push_cost ..).trans sz) ((AbelianGrowth.push_cost ..).trans sa)

#print axioms uniform

end WeightProof.DualOverlap
