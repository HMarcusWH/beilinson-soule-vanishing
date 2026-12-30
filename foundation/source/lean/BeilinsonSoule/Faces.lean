module

public import BeilinsonSoule.LinearGrowth

/-!
Coloring the large faces themselves. If a translate can be reached within
one color then the translating element, up to a fixed conjugation, belongs
to a subgroup of at most linear growth. No equivariant choice of a particular
containing simplex is assumed.
-/

@[expose] public section

namespace BeilinsonSoule.Faces

open Finset Overlap Growth Cover

variable {G : Type*} [Group G] [DecidableEq G] {V : Type*}

def motions (A : Finset G) (D : ℕ) :=
  ((A ×ˢ A).image (fun x => x.1*x.2⁻¹)).filter (fun g => gap A (move g A) ≤ D)

theorem mem_motions {D : ℕ} {A : Finset G} (h : D < A.card) {g : G} :
    g ∈ motions A D ↔ gap A (move g A) ≤ D := by
  constructor
  · intro q
    exact (mem_filter.mp q).2
  · intro q
    refine mem_filter.mpr ⟨?_, q⟩
    rw [gap, card_sdiff] at q
    have ne : 0 < (move g A ∩ A).card := by omega
    obtain ⟨x, hx⟩ := card_pos.mp ne
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    exact mem_image.mpr ⟨(g*y, y), mem_product.mpr ⟨(mem_inter.mp hx).2, hy⟩,
      mul_inv_cancel_right _ _⟩

theorem motions_sym {D : ℕ} {A : Finset G} (h : D < A.card) :
    1 ∈ motions A D ∧ ∀ g ∈ motions A D, g⁻¹ ∈ motions A D := by
  constructor
  · rw [mem_motions h, one_move, gap_self]
    exact Nat.zero_le _
  · intro g hg
    rw [mem_motions h] at hg ⊢
    rwa [← gap_flip g (A := A) (B := A) rfl]

theorem linear_motions {D : ℕ} {A : Finset G} (p : 0 < D) (sizeN : 6*D^2 ≤ A.card) :
    LinearGrowth (motions A D) := by
  have sq : D ≤ D^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right D p
  have h : D < A.card := by omega
  obtain ⟨unit, sym⟩ := motions_sym h
  exact linear_of_overlaps unit sym p sizeN (fun _ q => (mem_motions h).mp q)

variable (s : Finset V) (T : V → Finset G) (N k : ℕ)

def Large (F : Finset G) :=
  N ≤ F.card + k ∧ ∃ i ∈ s, ∃ a : G, F ⊆ move a (T i)

def Eligible (F : Finset G) (i : V) :=
  i ∈ s ∧ ∃ a : G, F ⊆ move a (T i)

theorem eligible_move (g : G) (F : Finset G) :
    Eligible s T (move g F) = Eligible s T F := by
  funext i
  apply propext
  constructor
  · rintro ⟨hi, a, sub⟩
    refine ⟨hi, g⁻¹*a, ?_⟩
    intro x hx
    rw [mul_move, mem_move, inv_inv]
    exact sub (mem_image.mpr ⟨x, hx, rfl⟩)
  · rintro ⟨hi, a, sub⟩
    refine ⟨hi, g*a, ?_⟩
    intro x hx
    rw [mul_move, mem_move]
    exact sub (mem_move.mp hx)

theorem indices [Nonempty V] :
    ∃ I : Finset G → V,
      (∀ F, Large s T N k F → Eligible s T F (I F)) ∧
        ∀ g F, I (move g F) = I F := by
  classical
  refine ⟨fun F => Classical.epsilon (Eligible s T F), ?_, ?_⟩
  · intro F h
    exact Classical.epsilon_spec (show ∃ i, Eligible s T F i from h.2)
  · intro g F
    dsimp only
    rw [eligible_move]

def Adjacent (f : Finset G → ℕ) (F H : Finset G) :=
  Large s T N k F ∧ Large s T N k H ∧ f F = f H ∧ (F ⊆ H ∨ H ⊆ F)

variable {s T N k}

theorem overlap {F H : Finset G} {i j : V} {a b : G}
    (hc : ∀ i, (T i).card = N)
    (lf : Large s T N k F) (lh : Large s T N k H) (comp : F ⊆ H ∨ H ⊆ F)
    (u : F ⊆ move a (T i)) (v : H ⊆ move b (T j)) :
    gap (T i) (move (a⁻¹*b) (T j)) ≤ k := by
  have sm : N ≤ (move b (T j) ∩ move a (T i)).card + k := by
    rcases comp with q | q
    · exact lf.1.trans (Nat.add_le_add_right (card_le_card (subset_inter (q.trans v) u)) _)
    · exact lh.1.trans (Nat.add_le_add_right (card_le_card (subset_inter v (q.trans u))) _)
  rw [← gap_move a, ← mul_move, mul_inv_cancel_left, gap, card_sdiff, size, hc]
  omega

/-- Telescoping along a path. Multiple frames above one vertex are allowed. -/
theorem follow {X : Type*} (P : X → Prop) (R : X → X → Prop)
    (Q : X → G → Prop) (C : X → Finset G)
    (idEdge : ∀ x, P x → R x x)
    (live : ∀ {x y}, R x y → P x)
    (pick : ∀ x, P x → ∃ w, Q x w)
    (edge : ∀ x y, R x y → ∀ w v, Q x w → Q y v → C x = C y ∧ w⁻¹*v ∈ C x)
    {r : ℕ} {x y : X} (path : Reaches R r x y) (px : P x)
    (w v : G) (wx : Q x w) (vy : Q y v) :
    C x = C y ∧ ∃ n, w⁻¹*v ∈ words (C x) n := by
  induction r generalizing y v with
  | zero =>
    change x = y at path
    subst y
    exact ⟨rfl, 1, by rw [words_one]; exact (edge _ _ (idEdge _ px) _ _ wx vy).2⟩
  | succ r ih =>
    rcases path with p | ⟨z, p, a⟩
    · exact ih p v vy
    · obtain ⟨u, uz⟩ := pick _ (live a)
      obtain ⟨eq, n, h⟩ := ih p u uz
      obtain ⟨e, m⟩ := edge z y a u v uz vy
      rw [← eq] at m
      refine ⟨eq.trans e, n+1, ?_⟩
      rw [words_succ]
      exact mem_times.mpr ⟨_, h, _, m, by rw [mul_assoc, mul_inv_cancel_left]⟩

/-- At most L colors and linear growth for each group of component motions.
A closed walk of length zero is included to cover elements fixing a face. -/
theorem stabilizers [Nonempty V] {L : ℕ} (p : 0 < L)
    (hc : ∀ i, (T i).card = N) (small : s.card < 2 ^ L)
    (scale : 0 < k) (sizeN : 6*((2*L-1)*k)^2 ≤ N) :
    ∃ f : Finset G → ℕ,
      (∀ g F, f (move g F) = f F) ∧
        ∀ F, Large s T N k F → f F < L ∧
          ∃ (a : G) (S : Finset G), LinearGrowth S ∧ 1 ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧
            ∀ (g : G) (r : ℕ), Reaches (Adjacent s T N k f) r F (move g F) →
              ∃ n, a⁻¹*g*a ∈ words S n := by
  obtain ⟨I, sel, inv⟩ := indices s T N k
  obtain ⟨color, c, u, ub, control⟩ := frames T k hc s small
  let f := fun F => color (I F)
  let D := (2*L-1)*k
  have pos : 0 < D := Nat.mul_pos (by omega) scale
  have square : D ≤ D^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right D pos
  have dn : D < N := by
    change 6*D^2 ≤ N at sizeN
    omega
  let C := fun F => motions (T (c (I F))) D
  let Q := fun F w => ∃ a : G, F ⊆ move a (T (I F)) ∧ a * (u (I F))⁻¹ = w
  have pick : ∀ F, Large s T N k F → ∃ w, Q F w := by
    intro F h
    obtain ⟨a, ha⟩ := (sel F h).2
    exact ⟨_, a, ha, rfl⟩
  have edge : ∀ F H, Adjacent s T N k f F H → ∀ w v, Q F w → Q H v →
      C F = C H ∧ w⁻¹*v ∈ C F := by
    rintro F H ⟨lf, lh, eq, comp⟩ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨e, moveBound⟩ := control _ (sel F lf).1 _ (sel H lh).1 eq _
      (overlap hc lf lh comp ha hb)
    constructor
    · unfold C
      rw [e]
    · unfold C
      rw [mem_motions (dn.trans_eq (hc _).symm), mul_inv_rev, inv_inv]
      simpa only [mul_assoc] using moveBound
  refine ⟨f, fun g F => by unfold f; rw [inv], ?_⟩
  intro F h
  have dn' : D < (T (c (I F))).card := dn.trans_eq (hc _).symm
  obtain ⟨unit, sym⟩ := motions_sym dn'
  obtain ⟨w, hw⟩ := pick _ h
  refine ⟨(ub _ (sel _ h).1).1, w, C F,
    linear_motions pos (sizeN.trans_eq (hc _).symm), unit, sym, ?_⟩
  intro g r path
  have moved : Q (move g F) (g*w) := by
    obtain ⟨a, ha, rfl⟩ := hw
    refine ⟨g*a, ?_, ?_⟩
    · rw [inv, mul_move]
      exact fun _ hx => mem_move.mpr (ha (mem_move.mp hx))
    · rw [inv, mul_assoc]
  have z := follow (Large s T N k) (Adjacent s T N k f) Q C
    (fun _ hx => ⟨hx, hx, rfl, Or.inl Subset.rfl⟩) (fun e => e.1) pick edge path h _ _ hw moved
  rw [mul_assoc]
  exact z.2

end BeilinsonSoule.Faces
