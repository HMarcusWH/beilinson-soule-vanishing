module

public import BeilinsonSoule.BarMatching

/-! The mixed chains in the proof of ONE-SIMPLEX. -/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Matching

open Finset Classical

variable {X I G : Type*} [Group G] [Fintype I] (A : Matching X I G)

def lists (P : X → I → G) : Chain X →ₗ[ℚ] Chain G :=
  ∑ i : I, push (fun j => P j i)

omit [Group G] in
theorem lists_eq (P : X → I → G) (z : Chain X) :
    lists P z = ∑ i : I, push (fun j => P j i) z := by
  simp [lists]

omit [Group G] in
theorem lists_d (P : X → I → G) (z : Chain X) :
    d (lists P z) = lists P (d z) := by
  simp only [lists_eq, map_sum, push_d]

omit [Group G] in
theorem lists_len {n : ℕ} (P : X → I → G) {z : Chain X} (h : Len n z) :
    Len n (lists P z) := by
  rw [lists_eq]
  apply over_sum
  intro i _
  exact len_push h _

def mixL (t : Chain X) : Chain (Wreath I G) →ₗ[ℚ] Chain G :=
  ∑ i : I, (finish (push (fun j => A.neg j i) t)).comp
    (push (fun x : Wreath I G => x.shift i))

def mixR (z : Chain (Wreath I G)) : Chain X →ₗ[ℚ] Chain G :=
  ∑ i : I, (join (push (fun x : Wreath I G => x.shift i) z)).comp
    (push (fun j => A.neg j i))

theorem mix_eq (z : Chain (Wreath I G)) (t : Chain X) :
    A.mixL t z = ∑ i : I, join (push (fun x : Wreath I G => x.shift i) z)
      (push (fun j => A.neg j i) t) := by
  simp [mixL]

theorem mix_swap (z : Chain (Wreath I G)) (t : Chain X) :
    A.mixR z t = A.mixL t z := by
  simp [mixR, mix_eq]

theorem mix_len {z : Chain (Wreath I G)} {n : ℕ} (h : Len n z) (v : List X) :
    Len (n+v.length) (A.mixL (b v) z) := by
  rw [mix_eq]
  apply over_sum
  intro i _
  exact join_len (len_push h _) (len_push (over_b rfl) _)

theorem mix_d {z : Chain (Wreath I G)} {n : ℕ} (h : Len n z) (t : Chain X) :
    d (A.mixL t z) = A.mixL t (d z) + sign n • A.mixL (d t) z := by
  simp only [mix_eq, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  exact sum_congr rfl fun i _ => by
    rw [d_join (len_push h _), ← push_d, ← push_d]

theorem mix_nil (z : Chain (Wreath I G)) : A.mixL (b []) z = Wreath.transfer z := by
  rw [mix_eq, Wreath.transfer_eq]
  apply sum_congr rfl
  intro i _
  rw [push_b]
  suffices e : ∀ l : Chain G, join l (b []) = l from e _
  intro l
  refine on_words (finish (b [])) LinearMap.id ?_ l
  intro w
  simp

theorem mix_start (v : List X) :
    A.mixL (b v) (b []) = lists A.neg (b v) := by
  simp [mix_eq, lists_eq]

theorem mix_stabilizer {u v : List X} {g : Wreath I G} (h : A.Fixes u g)
    (disj : ∀ j ∈ v, j ∉ u) (z : Chain (Wreath I G)) :
    coin (A.mixL (b v) (trans g z)) = coin (A.mixL (b v) z) := by
  rw [mix_eq, mix_eq, map_sum, map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp g.perm (fun i =>
    coin (join (push (fun x : Wreath I G => x.shift i) z)
      (push (fun j => A.neg j i) (b v)))))
  apply sum_congr rfl
  intro i _
  have right : push (fun j => A.neg j i) (b v) =
      trans (g.shift i) (push (fun j => A.neg j (g.perm i)) (b v)) := by
    rw [trans, push_comp, push_b, push_b]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact (h j (disj j hj) i).symm
  have left : push (fun x : Wreath I G => x.shift i) (trans g z) =
      trans (g.shift i) (push (fun x : Wreath I G => x.shift (g.perm i)) z) := by
    rw [trans, trans, push_comp, push_comp]
    rfl
  rw [left, right, trans, ← push_join]
  exact coin_trans _ _

theorem mix_desc {u v : List X} (ne : u ≠ []) (disj : ∀ j ∈ v, j ∉ u)
    {a b' : Chain (Wreath I G)} (ha : A.In u a) (hb : A.In u b')
    (e : coin a = coin b') :
    coin (A.mixL (b v) a) = coin (A.mixL (b v) b') := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u ne
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine coin_desc (A.edge i) (A.fits_edge hi) (coin.comp (A.mixL (b v))) ?_
    (Over.sub ha hb) (by rw [map_sub, e, sub_self])
  intro x y hx hy w
  exact A.mix_stabilizer (A.fixes hy hx) disj _

theorem mix_single {i : X} {v : List X} (disj : i ∉ v) :
    coin (A.mixL (b v) (b [A.edge i])) = coin (head 1 (lists A.pos (b v))) := by
  rw [mix_eq, lists_eq, map_sum, map_sum, map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (A.edge i).perm (fun j =>
    coin (head 1 (push (fun x => A.pos x j) (b v)))))
  apply sum_congr rfl
  intro j _
  rw [← coin_trans ((A.edge i).shift j)
      (head 1 (push (fun x => A.pos x ((A.edge i).perm j)) (b v)))]
  simp only [push_b, join_b, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    head_b, trans_b, mul_one, List.map_map]
  have e : v.map (fun x => A.neg x j) =
      v.map (((A.edge i).shift j * ·) ∘ (fun x => A.pos x ((A.edge i).perm j))) := by
    apply List.map_congr_left
    intro x hx
    exact (A.pair i x (fun eq => disj (eq ▸ hx)) j).symm
  rw [e]

end BeilinsonSoule.Bar.Matching
