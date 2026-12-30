module

public import BeilinsonSoule.BarTransversal

/-!
For each face keep all the frames realizing the chosen index. Invariance
of an index is weaker than an equivariant choice of a particular frame.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Finset Growth Overlap Faces

variable {G : Type*} [Group G] [DecidableEq G] {V : Type*}

def positions (F A : Finset G) (u : G) :=
  (((F ×ˢ A).image (fun x => x.1*x.2⁻¹)).filter (fun a => F ⊆ move a A)).image
    (fun a => a*u⁻¹)

theorem mem_positions {F A : Finset G} {u w : G} (h : F.Nonempty) :
    w ∈ positions F A u ↔ ∃ a : G, F ⊆ move a A ∧ a*u⁻¹ = w := by
  constructor
  · intro e
    obtain ⟨a, ha, rfl⟩ := mem_image.mp e
    exact ⟨a, (mem_filter.mp ha).2, rfl⟩
  · rintro ⟨a, sub, rfl⟩
    refine mem_image.mpr ⟨a, mem_filter.mpr ⟨?_, sub⟩, rfl⟩
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨(a*y,y), mem_product.mpr ⟨hx,hy⟩, mul_inv_cancel_right _ _⟩

theorem move_ne {F : Finset G} (ne : F.Nonempty) (a : G) : (move a F).Nonempty :=
  ne.image _

theorem positions_trans {F : Finset G} (ne : F.Nonempty) (A : Finset G) (g u : G) :
    positions (move g F) A u = move g (positions F A u) := by
  ext w
  rw [mem_positions (move_ne ne g), mem_move, mem_positions ne]
  constructor
  · rintro ⟨a, h, rfl⟩
    refine ⟨g⁻¹*a, ?_, mul_assoc _ _ _⟩
    intro x hx
    rw [mul_move, mem_move, inv_inv]
    exact h (mem_image.mpr ⟨x,hx,rfl⟩)
  · rintro ⟨a, h, e⟩
    refine ⟨g*a, ?_, by rw [mul_assoc, e, mul_inv_cancel_left]⟩
    rw [mul_move]
    exact fun _ hx => mem_move.mpr (h (mem_move.mp hx))

def Good (s : Finset V) (T : V → Finset G) (F : Finset G) :=
  F.Nonempty ∧ ∃ i ∈ s, ∃ a : G, F ⊆ move a (T i)

def Compares (F H : Finset G) := F ⊆ H ∨ H ⊆ F

structure Frames (s : Finset V) (T : V → Finset G) (M L : ℕ) where
  f : Finset G → ℕ
  c : Finset G → V
  U : Finset G → Finset G
  S : V → Finset G
  line : ∀ i, Lines (S i)
  bound : ∀ F, Good s T F → M < F.card → f F < L
  stable : ∀ a F, Good s T F → M < F.card →
    f (move a F) = f F ∧ c (move a F) = c F ∧ U (move a F) = move a (U F)
  ne : ∀ F, Good s T F → M < F.card → (U F).Nonempty
  step : ∀ F H, Good s T F → Good s T H → M < F.card → M < H.card →
    Compares F H → f F = f H → c F = c H ∧ Lines.Along (S (c F)) (U F) (U H)

variable {s : Finset V} {T : V → Finset G} {N M L k : ℕ}

theorem make_frames [Nonempty V] (p : 0 < L) (pk : 0 < k) (cut : M+1+k = N)
    (hc : ∀ i, (T i).card = N) (small : s.card < 2 ^ L)
    (amount : 6*((2*L-1)*k)^2 ≤ N) : Nonempty (Frames s T M L) := by
  obtain ⟨I, sel, inv⟩ := indices s T N k
  obtain ⟨f, c, u, ub, control⟩ := frames T k hc s small
  let D := (2*L-1)*k
  let S := fun i => motions (T i) D
  let U := fun F => positions F (T (I F)) (u (I F))
  have pos : 0 < D := Nat.mul_pos (by omega) pk
  have sq : D ≤ D^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right D pos
  have dn : ∀ i, D < (T i).card := by
    intro i
    change 6*D^2 ≤ N at amount
    rw [hc]
    omega
  have line : ∀ i, Nonempty (Lines (S i)) := by
    intro i
    obtain ⟨unit, sym⟩ := motions_sym (dn i)
    exact lines_of_virtual (virtually_cyclic unit sym
      (linear_motions pos (amount.trans_eq (hc _).symm)))
  have large : ∀ F, Good s T F → M < F.card → Large s T N k F :=
    fun F h b' => ⟨by omega, h.2⟩
  have usable : ∀ F, Good s T F → M < F.card → (U F).Nonempty := by
    intro F h b'
    obtain ⟨a, ha⟩ := (sel F (large F h b')).2
    exact ⟨_, (mem_positions h.1).mpr ⟨a,ha,rfl⟩⟩
  refine ⟨⟨fun F => f (I F), fun F => c (I F), U, S,
    fun i => Classical.choice (line i), ?_, ?_, usable, ?_⟩⟩
  · intro F h b'
    exact (ub _ (sel F (large F h b')).1).1
  · intro a F h _
    simp only [U, inv, positions_trans h.1, and_self]
  · intro F H gf gh bf bh comp eq
    have lf := large F gf bf
    have lh := large H gh bh
    have good : ∀ w ∈ U F, ∀ v ∈ U H,
        c (I F) = c (I H) ∧ InGroup (S (c (I F))) (w⁻¹*v) := by
      intro w hw v hv
      obtain ⟨a, ha, rfl⟩ := (mem_positions gf.1).mp hw
      obtain ⟨b, hb, rfl⟩ := (mem_positions gh.1).mp hv
      obtain ⟨e,q⟩ := control _ (sel _ lf).1 _ (sel _ lh).1 eq _
        (overlap hc lf lh comp ha hb)
      refine ⟨e, 1, ?_⟩
      rw [words_one, mul_inv_rev, inv_inv]
      apply (mem_motions (dn _)).mpr
      simpa only [mul_assoc] using q
    obtain ⟨w, hw⟩ := usable _ gf bf
    obtain ⟨v, hv⟩ := usable _ gh bh
    exact ⟨(good _ hw _ hv).1, fun _ a _ b' => (good _ a _ b').2⟩

end BeilinsonSoule.Bar
