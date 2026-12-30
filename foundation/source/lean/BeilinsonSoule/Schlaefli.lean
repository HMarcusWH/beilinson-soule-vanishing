module

public import BeilinsonSoule.RulingLinks
public import Mathlib.Data.Finset.Card

/-!
The 27 ruling classes of the blowup at six points, in coordinates at
one vertex. A spin vertex records an even subset of five indices.
Index a spin by its first four bits. The fifth bit is determined by parity.
The ten outer vertices specify one index and its value. Their traces on
the spin vertices are recorded as ten consecutive 16-bit masks, low first.
-/

@[expose] public section

namespace BeilinsonSoule.RulingLinks

private theorem avoidFive {V : Type*} [DecidableEq V] (T : Finset V)
    (size : 6 ≤ T.card) (a b c d e : V) :
    ∃ z ∈ T, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e := by
  by_contra miss
  have sub : T ⊆ ({a, b, c, d, e} : Finset V) := by
    intro z hz
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    exact miss ⟨z, hz, fun h => hn (.inl h), fun h => hn (.inr (.inl h)),
      fun h => hn (.inr (.inr (.inl h))), fun h => hn (.inr (.inr (.inr (.inl h)))),
      fun h => hn (.inr (.inr (.inr (.inr h))))⟩
  have s := Finset.card_le_card sub
  have b₁ := Finset.card_insert_le a ({b, c, d, e} : Finset V)
  have b₂ := Finset.card_insert_le b ({c, d, e} : Finset V)
  have b₃ := Finset.card_insert_le c ({d, e} : Finset V)
  have b₄ := Finset.card_insert_le d ({e} : Finset V)
  have b₅ := Finset.card_singleton e
  omega

namespace Schlaefli

abbrev Spin := Fin 16
abbrev Outer := Fin 10

inductive Vertex where
  | o
  | a (x : Spin)
  | b (i : Outer)

open Vertex

def slice (i : Outer) (x : Spin) : Prop :=
  Nat.testBit 0x69969669ff0000fff0f00f0fcccc3333aaaa5555 (16 * i.val + x.val) = true

instance (i : Outer) (x : Spin) : Decidable (slice i x) := by unfold slice; infer_instance

/-- Two distinct even subsets meet in the graph exactly at distance two. -/
def near (x y : Spin) : Prop := Nat.testBit 0xe880 (x.val ^^^ y.val) = false

instance (x y : Spin) : Decidable (near x y) := by unfold near; infer_instance

def comp (i j : Outer) : Prop := (i.val ^^^ j.val) ≠ 1

instance (i j : Outer) : Decidable (comp i j) := by unfold comp; infer_instance

def opp (i : Outer) (x : Spin) : Spin :=
  ⟨(x.val ^^^ (15 - 2^(i.val / 2) % 16)) % 16, Nat.mod_lt _ (by decide)⟩

def row (i : Outer) : Finset Spin :=
  match i.val with
  | 0 => {0, 2, 4, 6, 8, 10, 12, 14}
  | 1 => {1, 3, 5, 7, 9, 11, 13, 15}
  | 2 => {0, 1, 4, 5, 8, 9, 12, 13}
  | 3 => {2, 3, 6, 7, 10, 11, 14, 15}
  | 4 => {0, 1, 2, 3, 8, 9, 10, 11}
  | 5 => {4, 5, 6, 7, 12, 13, 14, 15}
  | 6 => {0, 1, 2, 3, 4, 5, 6, 7}
  | 7 => {8, 9, 10, 11, 12, 13, 14, 15}
  | 8 => {0, 3, 5, 6, 9, 10, 12, 15}
  | _ => {1, 2, 4, 7, 8, 11, 13, 14}

set_option maxHeartbeats 0 in
private theorem rows : ∀ i, 6 ≤ (row i).card ∧ ∀ x, x ∈ row i ↔ slice i x := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem except (i : Outer) (x y : Spin) (hx : slice i x) (hy : slice i y)
    (hne : y ≠ opp i x) : near x y := by
  revert i x y
  decide +kernel

set_option maxHeartbeats 0 in
private theorem separate : ∀ i j x, i ≠ j → comp i j → slice i x → slice j x →
    ¬ slice j (opp i x) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem triple : ∀ i j k, comp i j → comp i k → comp j k →
    ∃ x, slice i x ∧ slice j x ∧ slice k x := by
  decide +kernel

private theorem basics : (∀ x, near x x) ∧ (∀ i, comp i i) ∧
    (∀ x y, near x y → near y x) ∧ (∀ i j, comp i j → comp j i) := by
  decide +kernel

def adj : Vertex → Vertex → Prop
  | o, o => True
  | o, a _ | a _, o => True
  | o, b _ | b _, o => False
  | a x, a y => near x y
  | b i, a x | a x, b i => slice i x
  | b i, b j => comp i j

theorem refl : ∀ x, adj x x
  | o => trivial
  | a x => basics.1 x
  | b i => basics.2.1 i

theorem sym : ∀ {x y}, adj x y → adj y x := by
  rintro (_|x|i) (_|y|j) <;> simp only [adj] <;> try exact id
  · exact basics.2.2.1 _ _
  · exact basics.2.2.2 _ _

private theorem outer_spin (i : Outer) {v : Vertex} (l : adj o v) (r : adj (b i) v) :
    ∃ x, v = a x ∧ slice i x := by
  cases v with
  | o => exact False.elim r
  | a x => exact ⟨x, rfl, r⟩
  | b _ => exact False.elim l

theorem neighbors (u : Vertex) : Five adj (fun x => adj o x ∧ adj u x) := by
  by_cases hu : adj o u
  · exact ⟨⟨o, refl o, sym hu⟩, fun _ _ _ _ _ hx hy hw hd he =>
      ⟨o, ⟨refl o, sym hu⟩, sym hx.1, sym hy.1, sym hw.1, sym hd.1, sym he.1⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i, u = b i := by
    cases u with
    | b i => exact ⟨i, rfl⟩
    | _ => exact False.elim (hu trivial)
  obtain ⟨size, mem⟩ := rows i
  constructor
  · obtain ⟨x, e, _⟩ := triple i i i (refl (b i)) (refl (b i)) (refl (b i))
    exact ⟨a x, trivial, e⟩
  · intro v₁ v₂ v₃ v₄ v₅ h₁ h₂ h₃ h₄ h₅
    obtain ⟨x₁, rfl, t₁⟩ := outer_spin _ h₁.1 h₁.2
    obtain ⟨x₂, rfl, t₂⟩ := outer_spin _ h₂.1 h₂.2
    obtain ⟨x₃, rfl, t₃⟩ := outer_spin _ h₃.1 h₃.2
    obtain ⟨x₄, rfl, t₄⟩ := outer_spin _ h₄.1 h₄.2
    obtain ⟨x₅, rfl, t₅⟩ := outer_spin _ h₅.1 h₅.2
    obtain ⟨z, hz, e₁, e₂, e₃, e₄, e₅⟩ :=
      avoidFive _ size (opp i x₁) (opp i x₂) (opp i x₃) (opp i x₄) (opp i x₅)
    have h := (mem z).mp hz
    exact ⟨a z, ⟨trivial, h⟩, except _ _ _ t₁ h e₁, except _ _ _ t₂ h e₂,
      except _ _ _ t₃ h e₃, except _ _ _ t₄ h e₄, except _ _ _ t₅ h e₅⟩

private theorem outer {u} (h : ¬ adj o u) : ∃ i, u = b i := by
  cases u with
  | b i => exact ⟨i, rfl⟩
  | _ => exact False.elim (h trivial)

theorem covered : Cover adj o where
  refl := refl
  sym := sym
  one := neighbors
  two := by
    rintro u v uv x y ⟨ox, ux, vx⟩ ⟨oy, uy, vy⟩
    by_cases hu : adj o u
    · exact ⟨u, ⟨hu, refl _, sym uv⟩, sym ux, sym uy⟩
    by_cases hv : adj o v
    · exact ⟨v, ⟨hv, uv, refl _⟩, sym vx, sym vy⟩
    obtain ⟨i, rfl⟩ := outer hu
    obtain ⟨j, rfl⟩ := outer hv
    by_cases ij : i = j
    · subst j
      obtain ⟨z, ⟨oz, iz⟩, xz, yz, _⟩ := (neighbors (b i)).meet x y x y x
        ⟨ox, ux⟩ ⟨oy, uy⟩ ⟨ox, ux⟩ ⟨oy, uy⟩ ⟨ox, ux⟩
      exact ⟨z, ⟨oz, iz, iz⟩, xz, yz⟩
    obtain ⟨s, rfl, is'⟩ := outer_spin _ ox ux
    obtain ⟨t, rfl, it⟩ := outer_spin _ oy uy
    have ne : t ≠ opp i s := fun h =>
      separate i j s ij uv is' vx (h ▸ (show slice j t from vy) : slice j (opp i s))
    exact ⟨a t, ⟨oy, uy, vy⟩, except i s t is' it ne, refl _⟩
  three := by
    intro u v w uv uw vw
    by_cases hu : adj o u
    · exact ⟨u, ⟨hu, refl _, sym uv⟩, sym uw⟩
    by_cases hv : adj o v
    · exact ⟨v, ⟨hv, uv, refl _⟩, sym vw⟩
    by_cases hw : adj o w
    · exact ⟨w, ⟨hw, uw, vw⟩, refl _⟩
    obtain ⟨i, rfl⟩ := outer hu
    obtain ⟨j, rfl⟩ := outer hv
    obtain ⟨k, rfl⟩ := outer hw
    obtain ⟨x, ix, jx, kx⟩ := triple i j k uv uw vw
    exact ⟨a x, ⟨trivial, ix, jx⟩, kx⟩

theorem fill {G : Type*} [AddCommGroup G] (f : Vertex → Vertex → Vertex → G)
    (hf : ClosedTwo adj f)
    (sk : ∀ a b c, adj a b → adj a c → adj b c → f b a c = -f a b c) :
    ∃ l : Vertex → Vertex → G, (∀ a b, adj a b → l b a = -l a b) ∧
      ∀ a b c, adj a b → adj a c → adj b c → l b c - l a c + l a b = f a b c :=
  exactTwo covered f hf sk

/-- The preceding graph in the ruling complex is the five-dimensional
cross-polytope graph. -/
theorem fillEdge {G : Type*} [AddCommGroup G] (f : Outer → Outer → G)
    (hf : ∀ a b c, comp a b → comp a c → comp b c → f a b + f b c = f a c) :
    ∃ l : Outer → G, ∀ a b, comp a b → f a b = l b - l a := by
  let op (i : Outer) : Outer := ⟨(i.val ^^^ 1) % 10, Nat.mod_lt _ (by decide)⟩
  have far : ∀ i j, j ≠ op i → comp i j := by
    decide +kernel
  have many : Five comp (fun _ => True) := by
    refine ⟨⟨0, trivial⟩, ?_⟩
    intro i j k l m _ _ _ _ _
    obtain ⟨z, _, e₁, e₂, e₃, e₄, e₅⟩ := avoidFive
      ({0, 1, 2, 3, 4, 5} : Finset Outer) (by decide)
      (op i) (op j) (op k) (op l) (op m)
    exact ⟨z, trivial, far i z e₁, far j z e₂, far k z e₃, far l z e₄, far m z e₅⟩
  obtain ⟨l, hl⟩ := exactOne many f
    (fun a b c _ _ _ => hf a b c) (fun {_ _} h => basics.2.2.2 _ _ h)
  exact ⟨l, fun a b => hl a b trivial trivial⟩

end Schlaefli

end BeilinsonSoule.RulingLinks

#print axioms BeilinsonSoule.RulingLinks.Schlaefli.fill
#print axioms BeilinsonSoule.RulingLinks.Schlaefli.fillEdge
