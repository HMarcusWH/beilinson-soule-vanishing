import GoodPairs
import Torus

/-!
The intersection of the exterior and padded groups in rank at least seven.
No property of the enumeration of unordered pairs is used. A pair whose
coordinate is outside the padded block has its full row and column fixed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open PolyRep WeightProof.GoodPairs
open scoped Classical

namespace WeightProof.WedgeOverlap

variable {F : Type} [Field F] {n : ℕ} {u : n ≤ wedgeRank n}

private def pair (u : n ≤ wedgeRank n) (i : Fin n) : WedgeIndex n :=
  (wedgeEquiv n).symm (i.castLE u)

private def excluded (u : n ≤ wedgeRank n) : Finset (WedgeIndex n) :=
  Finset.univ.image (pair u)

private theorem few (u : n ≤ wedgeRank n) : (excluded u).card ≤ n :=
  Finset.card_image_le.trans (Fintype.card_fin n).le

private theorem outside {p : WedgeIndex n} (hp : p ∉ excluded u) :
    ¬ (wedgeEquiv n p).val < n := by
  intro hl
  let i : Fin n := ⟨_, hl⟩
  apply hp
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  exact (wedgeEquiv n).symm_apply_apply p

private def minor (x : Mat F n) (i j a b : Fin n) :=
  x i a * x j b - x i b * x j a

private theorem sorted (x : Mat F n) (g : SquareGL F n)
    (hx : (wedge n).run x = (SquareGL.pad F u g).val)
    (p r : WedgeIndex n) (h : p ∉ excluded u ∨ r ∉ excluded u) :
    minor x p.val.1 p.val.2 r.val.1 r.val.2 =
      minor 1 p.val.1 p.val.2 r.val.1 r.val.2 := by
  have he := wedge_entry x p r
  have e1 := wedge_entry (1 : Mat F n) p r
  have he' : ¬ ((wedgeEquiv n p).val < n ∧ (wedgeEquiv n r).val < n) := by
    rintro ⟨a,b⟩
    exact h.elim (fun h => outside h a) (fun h => outside h b)
  rw [hx, SquareGL.pad_val, Mat.pad_entry, dite_eq_right he'] at he
  rw [map_one, Matrix.one_apply] at e1
  exact he.symm.trans e1

private theorem minors (x : Mat F n) (g : SquareGL F n)
    (hx : (wedge n).run x = (SquareGL.pad F u g).val)
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (h : Good (excluded u) i j ∨ Good (excluded u) a b) :
    minor x i j a b = minor 1 i j a b := by
  have rows (p : WedgeIndex n)
      (hp : (p.val.1 = i ∧ p.val.2 = j) ∨ (p.val.1 = j ∧ p.val.2 = i)) :
      minor x p.val.1 p.val.2 a b = minor 1 p.val.1 p.val.2 a b := by
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact sorted x g hx p ⟨(a,b),h'⟩ (h.imp (fun e => e.2 _ hp)
        (fun e => e.2 _ (.inl ⟨rfl,rfl⟩)))
    have swap (y : Mat F n) : minor y p.val.1 p.val.2 a b = -minor y p.val.1 p.val.2 b a := by
      simp only [minor, neg_sub]
    rw [swap, swap (1 : Mat F n)]
    exact congrArg Neg.neg (sorted x g hx p ⟨(b,a),h'⟩ (h.imp
      (fun e => e.2 _ hp) (fun e => e.2 _ (.inr ⟨rfl,rfl⟩))))
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact rows ⟨(i,j),h'⟩ (.inl ⟨rfl,rfl⟩)
  have swap (y : Mat F n) : minor y i j a b = -minor y j i a b := by unfold minor; ring
  rw [swap, swap (1 : Mat F n)]
  exact congrArg Neg.neg (rows ⟨(j,i),h'⟩ (.inr ⟨rfl,rfl⟩))

private theorem off (hn : 7 ≤ n) (x : Mat F n) (g : SquareGL F n)
    (hx : (wedge n).run x = (SquareGL.pad F u g).val)
    (k i : Fin n) (hki : k ≠ i) : x k i = 0 := by
  obtain ⟨j, hji, hjk, h | h⟩ := common hn _ (few u) hki.symm
  · have eq : x k i * minor x i j i j =
        x i i * minor x k j i j + x j i * minor x i k i j := by unfold minor; ring
    rw [minors x g hx hji.symm hji.symm (.inr h), minors x g hx hjk.symm hji.symm (.inr h),
      minors x g hx hki.symm hji.symm (.inr h)] at eq
    simpa [minor, Matrix.one_apply, hji, hji.symm, hki, hjk.symm] using eq
  · have eq : x k i * minor x k j k j =
        x k k * minor x k j i j + x k j * minor x k j k i := by unfold minor; ring
    rw [minors x g hx hjk.symm hjk.symm (.inl h), minors x g hx hjk.symm hji.symm (.inl h),
      minors x g hx hjk.symm hki (.inl h)] at eq
    simpa [minor, Matrix.one_apply, hji, hjk, hjk.symm, hki] using eq

private theorem on_block (x : Mat F n) (g : SquareGL F n)
    (hx : (wedge n).run x = (SquareGL.pad F u g).val)
    (i j : Fin n) :
    g.val i j = minor x (pair u i).val.1 (pair u i).val.2 (pair u j).val.1 (pair u j).val.2 := by
  have h := wedge_entry x (pair u i) (pair u j)
  rw [hx, SquareGL.pad_val, Mat.pad_entry] at h
  simpa only [pair, Equiv.apply_symm_apply, Fin.val_castLE, dite_eq_left (And.intro i.isLt j.isLt),
    Fin.eta, minor] using h

private theorem block_off (hn : 7 ≤ n) (x : Mat F n) (g : SquareGL F n)
    (hx : (wedge n).run x = (SquareGL.pad F u g).val)
    (i j : Fin n) (h : i ≠ j) : g.val i j = 0 := by
  have hne : pair u i ≠ pair u j := by
    intro he
    have := (wedgeEquiv n).symm.injective he
    exact h (Fin.ext (congrArg (fun t : Fin (wedgeRank n) => t.val) this))
  have split (p r : WedgeIndex n) (hne : p ≠ r) :
      minor x p.val.1 p.val.2 r.val.1 r.val.2 = 0 := by
    have h1 := p.prop
    have h2 := r.prop
    have ne : p.val.1 ≠ r.val.1 ∨ p.val.2 ≠ r.val.2 :=
      not_and_or.mp fun he => hne (Subtype.ext (Prod.ext he.1 he.2))
    have nt : p.val.1 ≠ r.val.2 ∨ p.val.2 ≠ r.val.1 := by
      by_contra! hbad
      rw [hbad.1, hbad.2] at h1
      exact lt_asymm h1 h2
    unfold minor
    have a : x p.val.1 r.val.1 * x p.val.2 r.val.2 = 0 :=
      mul_eq_zero.mpr (ne.imp (off hn x g hx _ _) (off hn x g hx _ _))
    have b : x p.val.1 r.val.2 * x p.val.2 r.val.1 = 0 :=
      mul_eq_zero.mpr (nt.imp (off hn x g hx _ _) (off hn x g hx _ _))
    rw [a,b,sub_zero]
  rw [on_block x g hx, split _ _ hne]


private theorem nonzero (g : SquareGL F n) (ho : ∀ i j, i ≠ j → g.val i j = 0)
    (i : Fin n) : g.val i i ≠ 0 := by
  intro h
  have he (j : Fin n) : g.val i j = 0 := by
    by_cases hj : i = j
    · exact hj ▸ h
    exact ho i j hj
  have heq : (g.val * (g⁻¹).val) i i = 1 := by rw [Units.mul_inv, Matrix.one_apply_eq]
  simp [Matrix.mul_apply, he] at heq

private def incident (u : n ≤ wedgeRank n) (p : Fin n) :=
  Finset.univ.filter fun i => (pair u i).val.1 = p ∨ (pair u i).val.2 = p

private theorem shape (hn : 7 ≤ n) (u : n ≤ wedgeRank n) :
    ∃ S : Finset (Fin n), ∀ (F : Type) [Field F] (g : SquareGL F n),
      SquareGL.pad F u g ∈ ((wedge n).gl F).range →
      ∃ mult : F, ∀ i j, g.val i j = if i = j then (if i ∈ S then mult else 1) else 0 := by
  obtain ⟨p, hp⟩ := collapse hn _ (few u)
  refine ⟨incident u p, ?_⟩
  rintro F inst g ⟨v,hv⟩
  let x := v.val
  have hx : (wedge n).run x = (SquareGL.pad F u g).val := congrArg Units.val hv
  have hpair (i j) (h : Good (excluded u) i j) : x i i * x j j = 1 := by
    simpa [minor, Matrix.one_apply, h.1, h.1.symm, off hn x g hx i j h.1] using
      minors x g hx h.1 h.1 (.inl h)
  obtain ⟨t, ht, he⟩ := hp (fun i => x i i) hpair
  refine ⟨x p p * t, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left (rfl : i = i), on_block x g hx, minor,
      off hn x g hx _ _ (ne_of_lt (pair u i).prop), zero_mul, sub_zero]
    have hne := ne_of_lt (pair u i).prop
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (pair u i).val.1 = p
    · rw [ite_eq_left (Or.inl h), h, he (pair u i).val.2 (fun eq => hne (h.trans eq.symm))]
    by_cases h' : (pair u i).val.2 = p
    · rw [ite_eq_left (Or.inr h'), h', he _ h, mul_comm]
    rw [ite_eq_right (not_or.mpr ⟨h,h'⟩), he _ h, he _ h', ht]
  · rw [ite_eq_right hij]
    exact block_off hn x g hx i j hij

/-- Uniformly in the field, the part of the padded group in the exterior
image is contained in one diagonal torus with at most one free parameter.
The padded coordinates incident to a single index carry that parameter. -/
theorem contained (hn : 7 ≤ n) (u : n ≤ wedgeRank n) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ ∀ (F : Type) [Field F] (g : SquareGL F n),
      SquareGL.pad F u g ∈ ((wedge n).gl F).range → g ∈ (Torus.line F S).range := by
  obtain ⟨S, hS⟩ := shape hn u
  by_cases h : S.Nonempty
  · refine ⟨S, h, ?_⟩
    intro F inst g hmem
    obtain ⟨t, ht⟩ := hS F g hmem
    obtain ⟨i, hi⟩ := h
    have ne := nonzero g (fun j k hjk => by rw [ht, ite_eq_right hjk]) i
    rw [ht, ite_eq_left (rfl : i = i), ite_eq_left hi] at ne
    refine ⟨Units.mk0 t ne, Units.ext (Matrix.ext ?_)⟩
    intro j k
    rw [Torus.entry, ht]
    rfl
  · let e : Fin n := ⟨0, by omega⟩
    refine ⟨{e}, Finset.singleton_nonempty _, ?_⟩
    intro F inst g hmem
    obtain ⟨t, ht⟩ := hS F g hmem
    refine ⟨1, Units.ext (Matrix.ext ?_)⟩
    intro j k
    simp [Matrix.one_apply, ht, Finset.not_nonempty_iff_eq_empty.mp h]

private theorem third (hn : 7 ≤ n) (p : Fin n) : ∃ q, q ≠ p := by
  have h : ({p} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨q, fun e => hq (by rw [e]; exact Finset.mem_singleton_self _)⟩

private theorem inj_line (F : Type) [Field F] (hn : 7 ≤ n) (p : Fin n) :
    Function.Injective (((wedge n).gl F).comp (Torus.line F {p})) := by
  let f := ((wedge n).gl F).comp (Torus.line F {p})
  suffices hh : ∀ x, f x = 1 → x = 1 by
    intro x y he
    exact div_eq_one.mp (hh (x / y) (by rw [map_div]; exact div_eq_one.mpr he))
  intro x hx
  have hk : Torus.line F {p} x ∈ ((wedge n).gl F).ker := hx
  obtain ⟨i, hi⟩ := third hn p
  apply Units.ext
  rcases WedgeKernel.sign (by omega) _ hk with he | he
  · have h := congrArg (fun M : Mat F n => M p p) he
    simpa [Torus.entry] using h
  · have h := congrArg (fun M : Mat F n => M p p) he
    have e := congrArg (fun M : Mat F n => M i i) he
    simp [Torus.entry, hi] at h e
    change (x : F) = 1
    rw [h, Units.val_neg, Units.val_one, e.symm]

/-- In the exterior group itself the entire overlap lifts through a line
scaling just one of the original coordinates. Its determinant is the
identity, even if the overlap is trivial. -/
theorem lifts (hn : 7 ≤ n) (u : n ≤ wedgeRank n) :
    ∃ p : Fin n, ∀ (F : Type) [Field F],
      Function.Bijective ((Torus.det F n).comp (Torus.line F {p})) ∧
      Function.Injective (((wedge n).gl F).comp (Torus.line F {p})) ∧
      ∀ v, ((wedge n).gl F) v ∈ (SquareGL.pad F u).range →
        ((wedge n).gl F) v ∈ (((wedge n).gl F).comp (Torus.line F {p})).range := by
  obtain ⟨p, hp⟩ := collapse hn _ (few u)
  refine ⟨p, fun F _ => ⟨?_, inj_line F hn p, ?_⟩⟩
  · have e : (Torus.det F n).comp (Torus.line F {p}) = MonoidHom.id _ :=
      MonoidHom.ext fun x => by simp [Torus.det_line]
    rw [e]
    exact Function.bijective_id
  rintro v ⟨g, hv⟩
  let x := v.val
  have hx : (wedge n).run x = (SquareGL.pad F u g).val := congrArg Units.val hv.symm
  have hpair (i j) (h : Good (excluded u) i j) : x i i * x j j = 1 := by
    simpa [minor, Matrix.one_apply, h.1, h.1.symm, off hn x g hx i j h.1] using
      minors x g hx h.1 h.1 (.inl h)
  obtain ⟨t, ht, he⟩ := hp (fun i => x i i) hpair
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have h0 := nonzero v (off hn x g hx) p
  let y := Units.mk0 (x p p * t) (mul_ne_zero h0 ht0)
  have hy (i j : Fin n) : (Torus.line F {p} y).val i j = x i j * t := by
    rw [Torus.entry]
    by_cases h : i = j
    · subst j
      by_cases hi : i = p
      · subst i; simp [y]
      simp [hi, he _ hi, ht]
    rw [ite_eq_right h, off hn x g hx i j h, zero_mul]
  refine ⟨y, Units.ext ?_⟩
  change (wedge n).run (Torus.line F {p} y).val = (wedge n).run x
  apply Matrix.ext
  intro i j
  obtain ⟨a, rfl⟩ := (wedgeEquiv n).surjective i
  obtain ⟨b, rfl⟩ := (wedgeEquiv n).surjective j
  rw [wedge_entry, wedge_entry, hy, hy, hy, hy]
  have eq (a b : F) : a * t * (b * t) = a * b := by
    rw [mul_mul_mul_comm, ht, mul_one]
  rw [eq, eq]

#print axioms contained
#print axioms lifts

end WeightProof.WedgeOverlap
