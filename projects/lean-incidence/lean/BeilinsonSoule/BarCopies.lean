module

public import BeilinsonSoule.BarMoore

/-! Clearing coefficients into finite sheets and pairing equal bar faces. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Moore

open Finset Classical

variable {X I J : Type*}

def copies (s : Finset (List X)) (a : List X → ℕ) : Finset (Σ _ : List X, ℕ) :=
  s.sigma fun w => Finset.range (a w)

theorem enumerated (s : Finset (List X)) (a : List X → ℕ) :
    (∑ i : copies s a, b i.val.fst) = ∑ w ∈ s, (a w : ℚ) • b w := by
  have e := Finset.sum_attach (copies s a) (fun i => b i.fst)
  rw [← Finset.univ_eq_attach] at e
  rw [e, copies, sum_sigma]
  simp [← Nat.cast_smul_eq_nsmul ℚ]

theorem make_copies {n : ℕ} (s : Finset (List X)) (a : List X → ℕ)
    (len : ∀ w ∈ s, w.length = n) :
    ∃ (l : ℕ) (f : Fin l → List X), (∀ i, (f i).length = n) ∧
       (∑ i, b (f i)) = ∑ w ∈ s, (a w : ℚ) • b w := by
  let e := (Fintype.equivFin (copies s a)).symm
  refine ⟨_, fun i => (e i).val.fst, ?_, ?_⟩
  · intro i
    exact len _ (Finset.mem_sigma.mp (e i).property).1
  · exact (e.sum_comp (fun j => b j.val.fst)).trans (enumerated s a)

theorem scaled_integer (r : ℚ) (d : ℕ) (h : r.den ∣ d) :
    ∃ m : ℤ, (m : ℚ) = (d : ℚ) * r := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(k : ℤ)*r.num, ?_⟩
  have eq : (r.den : ℚ) * r = r.num := by
    exact (mul_comm _ _).trans ((div_eq_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mp
      r.num_div_den).symm
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm (r.den : ℚ), mul_assoc, eq]

theorem signed {z : Chain X} {n : ℕ} (len : Len n z) :
    ∃ (c l k : ℕ) (p : Fin l → List X) (q : Fin k → List X), 0 < c ∧
      (∀ i, (p i).length = n) ∧ (∀ j, (q j).length = n) ∧
      (c : ℚ) • z = (∑ i, b (p i)) - ∑ j, b (q j) := by
  let den : List X → ℕ := fun w => (z w).den
  let c := ∏ w ∈ z.support, den w
  have h : ∀ w, ∃ m : ℤ, (m : ℚ) = (c : ℚ) * z w := by
    intro w
    by_cases hw : w ∈ z.support
    · exact scaled_integer _ _ (dvd_prod_of_mem den hw)
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hw]⟩
  choose m hm using h
  obtain ⟨l,p,hp,ep⟩ := make_copies z.support (fun w => (m w).toNat) len
  obtain ⟨k,q,hq,eq⟩ := make_copies z.support (fun w => (-m w).toNat) len
  refine ⟨c,l,k,p,q,Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ => (z w).den_ne_zero),hp,hq,?_⟩
  conv_lhs => rw [← expand z, Finset.smul_sum]
  rw [ep, eq, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [smul_smul, ← hm w, ← sub_smul]
  have e := congrArg (Int.cast (R := ℚ)) (Int.toNat_sub_toNat_neg (m w))
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at e
  rw [e]

variable [Fintype I] [Fintype J]

theorem bag_count (p : I → List X) (w : List X) :
    ((∑ i, b (p i)) : Chain X) w =
       (Fintype.card {i // p i = w} : ℚ) := by
  rw [Finsupp.finsetSum_apply, Fintype.card_subtype]
  simp only [b, Finsupp.single_apply, Finset.sum_boole]

theorem match_faces (p : I → List X) (q : J → List X)
    (eq : (∑ i, b (p i)) = ∑ j, b (q j)) :
    ∃ e : J ≃ I, ∀ j, p (e j) = q j := by
  have h (w : List X) : Fintype.card {j // q j = w} = Fintype.card {i // p i = w} := by
    apply @Nat.cast_injective ℚ
    rw [← bag_count, ← bag_count, eq]
  let e (w : List X) := Fintype.equivOfCardEq (h w)
  let r := Equiv.sigmaFiberEquiv q
  refine ⟨r.symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv p)), ?_⟩
  intro j
  exact (e (q j) ⟨j,rfl⟩).property

end BeilinsonSoule.Bar.Moore
