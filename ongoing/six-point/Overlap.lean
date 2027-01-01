import Retraction

/-!
Project the exterior equation to the input group, retaining a cycle
on the intersection of the two images. A character on the input group
can then detect that cycle through a finite kernel. No estimate here
depends on the order of the field or the sizes of the coefficients.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Elimination
open scoped Classical

namespace WeightProof.Overlap

variable {G H T : Type} [Group G] [Group H] [Group T]
    {L J : G →* H} {d m k : ℕ} {c : ℤ}
    {z : Chain G} {a : Chain (G × G)} {b t : Chain H}

/-- Use a representative in each left coset of the padded group. If it
meets the other image, choose a representative there. -/
theorem project (L : G →* H) (J : T →* H) (hj : Function.Injective J) :
    ∃ r : H → T, Function.LeftInverse r J ∧
      (∀ x g, r (x * J g) = r x * g) ∧ (∀ x, J (r (L x)) ∈ L.range) := by
  let C (x : H) : Set H := {u | u⁻¹ * x ∈ J.range}
  have choose_rep (S : Set H) : ∃ t, (S.Nonempty → t ∈ S) ∧ (1 ∈ S → t = 1) ∧
      ((∃ h ∈ S, h ∈ L.range) → t ∈ L.range) := by
    by_cases h : 1 ∈ S
    · exact ⟨1, fun _ => h, fun _ => rfl, fun _ => L.range.one_mem⟩
    by_cases g : ∃ x ∈ S, x ∈ L.range
    · obtain ⟨x, hx, hr⟩ := g
      exact ⟨x, fun _ => hx, fun he => (h he).elim, fun _ => hr⟩
    by_cases hs : S.Nonempty
    · exact ⟨hs.choose, fun _ => hs.choose_spec, fun he => (h he).elim, fun e => (g e).elim⟩
    exact ⟨1, fun e => (hs e).elim, fun _ => rfl, fun _ => L.range.one_mem⟩
  choose t ht using choose_rep
  have self (x : H) : x ∈ C x := by
    change x⁻¹ * x ∈ J.range
    simp
  have hr (x : H) : (t (C x))⁻¹ * x ∈ J.range := (ht _).1 ⟨x, self x⟩
  choose r he using (show ∀ x, ∃ y, J y = (t (C x))⁻¹ * x from hr)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x
    have h : 1 ∈ C (J x) := by
      change 1⁻¹ * J x ∈ J.range
      rw [inv_one, one_mul]
      exact ⟨x, rfl⟩
    apply hj
    rw [he, (ht _).2.1 h, inv_one, one_mul]
  · intro x g
    have hc : C (x * J g) = C x := by
      ext u
      change u⁻¹ * (x * J g) ∈ J.range ↔ u⁻¹ * x ∈ J.range
      rw [← mul_assoc]
      exact J.range.mul_mem_cancel_right ⟨g, rfl⟩
    apply hj
    rw [map_mul, he, he, hc, mul_assoc]
  · intro x
    rw [he]
    exact L.range.mul_mem (L.range.inv_mem ((ht _).2.2 ⟨_, self _, x, rfl⟩)) ⟨x, rfl⟩

/-- Only the surviving heads of the raw boundary have to act
equivariantly. A choice of representatives prior to normalization is
allowed. -/
def Represented (J : G →* H) (d m : ℕ) (b : Chain H) : Prop :=
  ∃ x ∈ Degree H (d+1), N x = b ∧ x.support.card ≤ m ∧ Retraction.Heads J.range x

theorem represented (hb : b ∈ Graded H (d+1)) (hs : b.support.card ≤ m)
    (hh : Retraction.Heads J.range b) : Represented J d m b :=
  ⟨b, graded_le hb, N_eq hb, hs, hh⟩

theorem commutes {x : Chain H} {r : H → G}
    (h : ∀ y g, r (y * J g) = r y * g) (hh : Retraction.Heads J.range x) :
    bd (N (send r x)) = N (send r (bd x)) := by
  rw [bd_N, bd_eq, raw_send, bd_eq, expand (raw x)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨g, hg⟩ := J.range.inv_mem (hh s hs)
  have e : r ∘ (· * s.head⁻¹) = (· * g) ∘ r := funext fun y => by
    simp only [Function.comp_apply, ← hg, h]
  rw [N_one, core, tag, ← send_one, send_send, e, ← send_send, N_send]

private theorem push_labels (L : G →* H) (z : Chain G) :
    ∀ x ∈ labels (push L z), x ∈ L.range := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (show s ∈ (z.mapDomain (Slat.map L)).support from hs))
  rw [SixPoint.Diagonal.entries_map] at hxs
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hxs
  exact ⟨g, rfl⟩

/-- Transfer a relation with an arbitrary chain on the other subgroup.
Only the projected chain has to be a cycle, and that follows from the
relation. The input chain on that subgroup need not be a push of `z`. -/
theorem transfer_relative (φ : T →* G) (hj : Function.Injective J) (hi : Function.Injective φ)
    (ho : ∀ g, J g ∈ L.range → g ∈ φ.range) (hz : z ∈ Cycle G d)
    (rep : Represented J d m b) (st : t.support.card ≤ m)
    (ht : ∀ x ∈ labels t, x ∈ L.range) (eb : bd b = t - (c : ℚ) • push J z) :
    ∃ y ∈ Cycle T d, y.support.card ≤ m ∧
      ∃ w ∈ Graded G (d+1), w.support.card ≤ m ∧ bd w = push φ y - (c : ℚ) • z := by
  obtain ⟨x, hx, ex, sx, hh⟩ := rep
  obtain ⟨r, hr, he, hp⟩ := project L J hj
  choose f hf using (show ∀ g, ∃ t, φ t = r (L g) from fun g => ho _ (hp g))
  have tg : t ∈ Graded H d := by
    have hg : b ∈ Graded H (d+1) := ex ▸ N_graded hx
    rw [← sub_add_cancel t ((c : ℚ) • push J z), ← eb]
    exact (Graded ..).add_mem (bd_graded hg) ((Graded ..).smul_mem _ (push_graded J hz.1))
  let v := send (Function.invFun L) t
  have hv : v ∈ Degree G d := send_degree _ (graded_le tg)
  have sv : v.support.card ≤ m := (Cone.map_bound (Slat.map (Function.invFun L)) t).trans st
  have ev : send L v = t := by
    unfold v
    rw [send_send]
    exact send_fixed _ _ (fun g hg => Function.invFun_eq (ht g hg))
  let y := N (send f v)
  let w := N (send r x)
  have hw : w ∈ Graded G (d+1) := N_graded (send_degree _ hx)
  have ew : bd w = push φ y - (c : ℚ) • z := by
    have eq : bd x = bd b := by rw [← ex, bd_N]
    unfold w y
    rw [commutes he hh, eq, eb, map_sub, map_smul, map_sub, map_smul, ← N_push]
    change N (send r t) - (c : ℚ) • N (send r (send J z)) =
      N (send φ (send f v)) - (c : ℚ) • z
    rw [send_send, send_send, show (φ : T → G) ∘ f = r ∘ L from funext hf,
      ← send_send r L, ev, hr.id, send_id, N_eq hz.1]
  have cy : y ∈ Cycle T d := by
    refine ⟨N_graded (send_degree _ hv), ?_⟩
    apply LinearMap.mem_ker.mpr
    obtain ⟨u, hu⟩ := hi.exists_leftInverse
    apply push_inj φ u hu
    have e := congrArg bd ew
    rw [bd_bd, map_sub, map_smul, hz.2, smul_zero, sub_zero, bd_push] at e
    rw [map_zero, e]
  exact ⟨y, cy, (Cone.map_bound core _).trans ((Cone.map_bound (Slat.map f) v).trans sv),
    w, hw, (Cone.map_bound core _).trans ((Cone.map_bound (Slat.map r) x).trans sx), ew⟩


/-- At the cost of the exterior representative, move the problem to
any subgroup containing the pullback of the intersection. -/
theorem transfer (φ : T →* G) (hj : Function.Injective J) (hi : Function.Injective φ)
    (ho : ∀ g, J g ∈ L.range → g ∈ φ.range) (hz : z ∈ Cycle G d)
    (hs : z.support.card ≤ m) (rep : Represented J d m b)
    (eb : bd b = push L z - (c : ℚ) • push J z) :
    ∃ y ∈ Cycle T d, y.support.card ≤ m ∧
      ∃ w ∈ Graded G (d+1), w.support.card ≤ m ∧ bd w = push φ y - (c : ℚ) • z :=
  transfer_relative φ hj hi ho hz rep ((AbelianGrowth.push_cost L z).trans hs)
    (push_labels L z) eb

variable {A : Type} [CommGroup A]

def cost (d m k B : ℕ) :=
  (m + (m+B)*(d+2)) * KernelPrism.price k d + (m+B) + m

/-- It is enough that a character detect the subgroup up to bounded
kernel and be onto there. The diagonal witness supplies the filling
after applying the character. -/
theorem fill_relative (φ : T →* G) (χ : G →* A) (hj : Function.Injective J)
    (hi : Function.Injective φ) (ho : ∀ g, J g ∈ L.range → g ∈ φ.range)
    (hu : Function.Surjective (χ.comp φ)) [Fintype (χ.comp φ).ker]
    (hk : Fintype.card (χ.comp φ).ker ≤ k)
    (hc : c ≠ 0) (hz : z ∈ Cycle G d) (rep : Represented J d m b)
    (st : t.support.card ≤ m) (ht : ∀ x ∈ labels t, x ∈ L.range)
    (eb : bd b = t - (c : ℚ) • push J z)
    {B : ℕ} (hf : Filled d B (push χ z)) : Filled d (cost d m k B) z := by
  obtain ⟨y, cy, sy, w, hw, sw, ew⟩ := transfer_relative φ hj hi ho hz rep st ht eb
  obtain ⟨p, hp, ep, sp⟩ := hf
  let v := push χ w + (c : ℚ) • p
  have hv : v ∈ Graded A (d+1) := (Graded ..).add_mem (push_graded χ hw)
    ((Graded ..).smul_mem _ hp)
  have sv : v.support.card ≤ m + B :=
    (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add ((AbelianGrowth.push_cost χ w).trans sw)
        ((Finset.card_le_card Finsupp.support_smul).trans sp)))
  have ev : bd v = push (χ.comp φ) y := by
    unfold v
    rw [map_add, bd_push, map_smul, ep, ew, map_sub, map_smul, push_push, sub_add_cancel]
  obtain ⟨u, hU, eU, sU⟩ := KernelPrism.lift_fill (χ.comp φ) k hk cy hv ev (fun t _ => hu t)
  have ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  refine ⟨(c : ℚ)⁻¹ • (push φ u - w),
    (Graded ..).smul_mem _ ((Graded ..).sub_mem (push_graded φ hU) hw), ?_, ?_⟩
  · rw [map_smul, map_sub, bd_push, eU, ew, sub_sub_cancel, inv_smul_smul₀ ne]
  refine (Finset.card_le_card Finsupp.support_smul).trans ((Cone.sub_bound ..).trans
    (Nat.add_le_add ((AbelianGrowth.push_cost φ u).trans (sU.trans ?_)) sw))
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add sy
    (Nat.mul_le_mul_right _ sv))) sv

/-- The exterior equation gives the relative relation with `t = push L z`. -/
theorem fill (φ : T →* G) (χ : G →* A) (hj : Function.Injective J)
    (hi : Function.Injective φ) (ho : ∀ g, J g ∈ L.range → g ∈ φ.range)
    (hu : Function.Surjective (χ.comp φ)) [Fintype (χ.comp φ).ker]
    (hk : Fintype.card (χ.comp φ).ker ≤ k)
    (hc : c ≠ 0) (hz : z ∈ Cycle G d) (hs : z.support.card ≤ m)
    (rep : Represented J d m b) (eb : bd b = push L z - (c : ℚ) • push J z)
    {B : ℕ} (hf : Filled d B (push χ z)) : Filled d (cost d m k B) z :=
  fill_relative φ χ hj hi ho hu hk hc hz rep ((AbelianGrowth.push_cost L z).trans hs)
    (push_labels L z) eb hf

/-- A uniform bound from a relative relation modulo the chains on the
other image. No condition on the origin of `t` is used. -/
theorem relative (d m k : ℕ) (hd : 2 ≤ d) :
    ∃ B, ∀ (G H T A : Type) [Group G] [Group H] [Group T] [CommGroup A]
      (L J : G →* H) (φ : T →* G) (χ : G →* A),
      Function.Injective J → Function.Injective φ → (∀ g, J g ∈ L.range → g ∈ φ.range) →
      Function.Surjective (χ.comp φ) → ∀ [Fintype (χ.comp φ).ker],
      Fintype.card (χ.comp φ).ker ≤ k → ∀ c : ℤ, c ≠ 0 →
      ∀ (z : Chain G) (a : Chain (G × G)) (b t : Chain H),
      z ∈ Cycle G d → a ∈ Graded (G × G) (d+1) → bd a = AbelianGrowth.reduced G z →
      z.support.card ≤ m → a.support.card ≤ m → Represented J d m b →
      t.support.card ≤ m → (∀ x ∈ labels t, x ∈ L.range) →
      bd b = t - (c : ℚ) • push J z → Filled d B z := by
  obtain ⟨B, hB⟩ := AbelianGrowth.uniform d m hd
  refine ⟨cost d m k B, ?_⟩
  intro G H T A g h tInst aInst L J φ χ hj hi ho hu fin hk c hc z a b t hz ha ea sz sa rep st ht eb
  apply fill_relative φ χ hj hi ho hu hk hc hz rep st ht eb
  have e : bd (push (χ.prodMap χ) a) = AbelianGrowth.reduced A (push χ z) := by
    rw [bd_push, ea, AbelianGrowth.push_reduced]
  exact hB A _ _ (push_cycle χ hz) (push_graded _ ha) e
    ((AbelianGrowth.push_cost ..).trans sz) ((AbelianGrowth.push_cost ..).trans sa)

/-- Uniform across all the groups, homomorphisms and nonzero coefficients.
No order bound on the intersection or either group is imposed. -/
theorem uniform (d m k : ℕ) (hd : 2 ≤ d) :
    ∃ B, ∀ (G H T A : Type) [Group G] [Group H] [Group T] [CommGroup A]
      (L J : G →* H) (φ : T →* G) (χ : G →* A),
      Function.Injective J → Function.Injective φ → (∀ g, J g ∈ L.range → g ∈ φ.range) →
      Function.Surjective (χ.comp φ) → ∀ [Fintype (χ.comp φ).ker],
      Fintype.card (χ.comp φ).ker ≤ k → ∀ c : ℤ, c ≠ 0 → ∀ z a b,
      Witness d L J c z a b → z.support.card ≤ m → a.support.card ≤ m →
      Represented J d m b → Filled d B z := by
  obtain ⟨B, hB⟩ := relative d m k hd
  refine ⟨B, ?_⟩
  intro G H T A g h t aInst L J φ χ hj hi ho hu fin hk c hc z a b ht sz sa rep
  exact hB G H T A L J φ χ hj hi ho hu hk c hc z a b (push L z)
    ⟨ht.1, ht.2.2.2.1⟩ ht.2.1 ht.2.2.2.2.1 sz sa rep ((AbelianGrowth.push_cost L z).trans sz)
    (push_labels L z) ht.2.2.2.2.2

/-- Keep only a part of the exterior witness that admits a representative
with heads in the padded subgroup. The remaining boundary must be supported
on the other image. The discarded chain can have arbitrary support, and
its own raw face heads are unrestricted. -/
theorem mixed (d m k : ℕ) (hd : 2 ≤ d) :
    ∃ B, ∀ (G H T A : Type) [Group G] [Group H] [Group T] [CommGroup A]
      (L J : G →* H) (φ : T →* G) (χ : G →* A),
      Function.Injective J → Function.Injective φ → (∀ g, J g ∈ L.range → g ∈ φ.range) →
      Function.Surjective (χ.comp φ) → ∀ [Fintype (χ.comp φ).ker],
      Fintype.card (χ.comp φ).ker ≤ k → ∀ c : ℤ, c ≠ 0 → ∀ z a b,
      Witness d L J c z a b → z.support.card ≤ m → a.support.card ≤ m →
      ∀ b' : Chain H, Represented J d m b' →
      (∀ x ∈ labels (bd (b - b')), x ∈ L.range) → Filled d B z := by
  let M := m * (d+2) + m
  have hm : m ≤ M := Nat.le_add_left ..
  obtain ⟨B, hB⟩ := relative d M k hd
  refine ⟨B, ?_⟩
  intro G H T A g h tInst aInst L J φ χ hj hi ho hu fin hk c hc z a b ht sz sa b' rep hl
  obtain ⟨v, hv, ev, sv, hh⟩ := rep
  let t := bd b' + (c : ℚ) • push J z
  have sb : (bd b').support.card ≤ m * (d+2) := by
    rw [← ev, bd_N, bd_eq]
    exact (Cone.map_bound core _).trans ((Cone.raw_bound hv).trans (Nat.mul_le_mul_right _ sv))
  have st : t.support.card ≤ M :=
    (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add sb ((Finset.card_le_card Finsupp.support_smul).trans
        ((AbelianGrowth.push_cost J z).trans sz))))
  have e : t = push L z - bd (b - b') := by
    rw [map_sub, ht.2.2.2.2.2, ← sub_add, sub_sub_cancel]
    exact add_comm ..
  have het (x) (hx : x ∈ labels t) : x ∈ L.range := by
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
    rw [e] at hs
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with hs | hs
    · exact push_labels L z x (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩)
    · exact hl x (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩)
  exact hB G H T A L J φ χ hj hi ho hu hk c hc z a b' t ⟨ht.1, ht.2.2.2.1⟩
    ht.2.1 ht.2.2.2.2.1 (sz.trans hm) (sa.trans hm) ⟨v, hv, ev, sv.trans hm, hh⟩ st het
    (add_sub_cancel_right _ _).symm

#print axioms project
#print axioms represented
#print axioms commutes
#print axioms transfer_relative
#print axioms transfer
#print axioms fill_relative
#print axioms fill
#print axioms relative
#print axioms uniform
#print axioms mixed

end WeightProof.Overlap
