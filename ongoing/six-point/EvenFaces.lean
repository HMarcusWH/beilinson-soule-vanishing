import FaceCount
import OddFace
import LowTarget

/-!
Two ordinary faces shared with a tuple of distinct vertices force an
adjacent transposition. A partner of this form cannot also contribute a
third nonleading face by normalizing its leading deletion in degree at
least four. In even degree all ordinary nonleading faces survive, so
each partner covers at most two of the required faces.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.SmallBudget SixPoint.FaceCount WeightProof
open scoped Classical

namespace SixPoint.EvenFaces

variable {G : Type} {d : ℕ}

private inductive Swap : Slat G → Slat G → Prop
  | final (x y : G) : Swap (add x (tip y)) (add y (tip x))
  | pair (x y : G) (s : Slat G) : Swap (add x (add y s)) (add y (add x s))
  | later (x : G) {s t : Slat G} : Swap s t → Swap (add x s) (add x t)

private theorem descend {x : G} {s u : Slat G} (hp : 0 < s.len)
    (h : (add x s).Touches u) (hu : u.head = x) : ∃ v, s.Touches v ∧ u = add x v := by
  cases h with
  | first =>
    cases s with
    | tip => simp [len] at hp
    | add y v => exact ⟨v, .first y v, congrArg (fun z => add z v) hu⟩
  | second => simp [len] at hp
  | later _ h => exact ⟨_, h, rfl⟩

private theorem next {x : G} {s u : Slat G} (h : (add x s).Touches u) :
    u = s ∨ u.head = x := by cases h <;> simp [head]

private theorem distinct {x : G} {s : Slat G}
    (hi : (add x s).len < (entries (add x s)).card) :
    x ∉ entries s ∧ s.len < (entries s).card := by
  rw [len, entries] at hi
  constructor
  · intro hm
    rw [Finset.card_insert_of_mem hm] at hi
    exact hi.not_ge (entries_le s)
  · have := Finset.card_insert_le x (entries s)
    omega

private theorem swapped {s t u v : Slat G} (hl : s.len = t.len) (hn : s ≠ t)
    (hi : s.len < (entries s).card) (hu : s.Touches u) (hu' : t.Touches u)
    (hv : s.Touches v) (hv' : t.Touches v) (hne : u ≠ v) : Swap s t := by
  induction s generalizing t u v with
  | tip => cases hu
  | add x s ih =>
    cases t with
    | tip => simp [len] at hl
    | add y t =>
      have he := Nat.succ.inj hl
      obtain ⟨hm, hi'⟩ := distinct hi
      by_cases hxy : x = y
      · subst y
        have hst : s ≠ t := fun h => hn (congrArg (add x) h)
        have head_eq {p : Slat G} (a : (add x s).Touches p) (b : (add x t).Touches p) :
            p.head = x := by
          by_contra h
          exact hst (((next a).resolve_right h).symm.trans ((next b).resolve_right h))
        have hu₁ := head_eq hu hu'
        have hv₁ := head_eq hv hv'
        by_cases hp : 0 < s.len
        · obtain ⟨a, ha, rfl⟩ := descend hp hu hu₁
          obtain ⟨b, hb, rfl⟩ := descend hp hv hv₁
          obtain ⟨c, hc, ec⟩ := descend (he ▸ hp) hu' hu₁
          obtain ⟨e, hd, ed⟩ := descend (he ▸ hp) hv' hv₁
          rw [← (add.inj ec).2] at hc
          rw [← (add.inj ed).2] at hd
          exact .later x (ih he hst hi' ha hc hb hd (fun h => hne (congrArg (add x) h)))
        cases s with
        | add => simp [len] at hp
        | tip =>
          have tip_eq {a : G} {p : Slat G} (h : (add x (tip a)).Touches p)
              (e : p.head = x) : p = tip x := by
            cases h with
            | first => exact congrArg tip e
            | second => rfl
            | later _ h => cases h
          exact (hne ((tip_eq hu hu₁).trans (tip_eq hv hv₁).symm)).elim
      have either {p : Slat G} (a : (add x s).Touches p) (b : (add y t).Touches p) :
          p = s ∨ p = t := by
        rcases next a with h | h
        · exact .inl h
        exact .inr ((next b).resolve_right (fun e => hxy (h.symm.trans e)))
      have cross : (add x s).Touches t ∧ (add y t).Touches s ∧ s ≠ t := by
        rcases either hu hu' with h | h <;> rcases either hv hv' with g | g <;> subst u v <;>
          first | exact ⟨hv, hu', hne⟩ | exact ⟨hu, hv', hne.symm⟩ | contradiction
      obtain ⟨hts, hst, hne'⟩ := cross
      have h₁ := (next hts).resolve_left hne'.symm
      have h₂ := (next hst).resolve_left hne'
      cases s with
      | tip a =>
        cases t with
        | add => simp [len] at he
        | tip b =>
          change b = x at h₁
          change a = y at h₂
          subst a b
          exact .final x y
      | add a s =>
        cases t with
        | tip => simp [len] at he
        | add b t =>
          change b = x at h₁
          change a = y at h₂
          subst a b
          obtain ⟨p, hp, ep⟩ := descend (by simp [len]) hst rfl
          rw [← (add.inj ep).2] at hp
          have eq := (next hp).resolve_right (fun e => hm (Finset.mem_insert_of_mem
            (show x ∈ entries s by rw [← e]; exact mem_entries.mpr (vertex_head s))))
          subst t
          exact .pair x y s

variable [Group G]

private theorem tag_add (x a : G) (s : Slat G) :
    (add x s).tag a = add (x * a) (s.tag a) := rfl

private theorem swap_tag {s t : Slat G} (h : Swap s t) {a : G} (ha : a ≠ 1)
    (he : t = s.tag a) : s.len = 1 ∧ a * a = 1 := by
  cases h with
  | final x y =>
    obtain ⟨e, e'⟩ := add.inj he
    change y = x * a at e
    have e₁ : x = y * a := tip.inj e'
    rw [e, mul_assoc] at e₁
    exact ⟨rfl, mul_left_cancel ((e₁.symm).trans (mul_one x).symm)⟩
  | pair x y s =>
    have e : s = s.tag a := (add.inj (add.inj he).2).2
    have e' := congrArg head e
    rw [head_tag] at e'
    exact (ha (mul_left_cancel (e'.symm.trans (mul_one _).symm))).elim
  | later x h =>
    have e : x = x * a := (add.inj he).1
    exact (ha (mul_left_cancel (e.symm.trans (mul_one _).symm))).elim

private theorem forced {s t w : Slat G} (h : Swap s t) {a b : G} (ha : a ≠ 1)
    (hw : s.Touches w) (hn : ¬ t.Touches w) (he : t = add b (w.tag a)) :
    a * a = 1 ∧ s.head = t.head ∧ (2 < s.len → (front s).head = s.head * a) := by
  induction h generalizing w b with
  | final x y =>
    cases hw with
    | first => exact (hn (.second _ _)).elim
    | second => exact (hn (.first _ _)).elim
    | later _ h => cases h
  | pair x y s =>
    cases hw with
    | first => exact (hn (.later _ (.first _ _))).elim
    | later _ h =>
      have e : x = x * a := (add.inj (add.inj he).2).1
      exact (ha (mul_left_cancel (e.symm.trans (mul_one _).symm))).elim
  | @later x s t h ih =>
    cases hw with
    | first =>
      obtain ⟨hl, he'⟩ := swap_tag h ha (add.inj he).2
      exact ⟨he', rfl, by simp [len, hl]⟩
    | second => cases h
    | later _ hw =>
      rw [tag_add] at he
      obtain ⟨e, e', _⟩ := ih hw (fun ht => hn (.later _ ht)) (add.inj he).2
      exact ⟨e, rfl, fun _ => e'.trans (congrArg head (add.inj he).2)⟩

private theorem no_third {s t u v w : Slat G} (hd : 4 ≤ d) (hs : s.len = d) (ht : t.len = d)
    (hs' : s.head = 1) (ht' : t.head = 1) (hn : s ≠ t) (hi : d < (entries s).card)
    (hu : s.Touches u) (hu' : t.Touches u) (hu₁ : u.head = 1)
    (hv : s.Touches v) (hv' : t.Touches v) (hv₁ : v.head = 1) (hne : u ≠ v)
    (hw : s.Touches w) (hw₁ : w.head = 1) (hew : w = (front t).core) : t.Touches w := by
  cases s with
  | tip => simp [len] at hs; omega
  | add x s =>
    cases t with
    | tip => simp [len] at ht; omega
    | add y t =>
      change x = 1 at hs'
      change y = 1 at ht'
      subst x y
      obtain ⟨hm, hi'⟩ := distinct (hs.trans_lt hi)
      rw [len] at hs ht
      obtain ⟨a, ha, rfl⟩ := descend (by omega) hu hu₁
      obtain ⟨b, hb, rfl⟩ := descend (by omega) hv hv₁
      obtain ⟨c, hc, rfl⟩ := descend (by omega) hw hw₁
      obtain ⟨p, hp, ep⟩ := descend (by omega) hu' hu₁
      obtain ⟨q, hq, eq⟩ := descend (by omega) hv' hv₁
      rw [← (add.inj ep).2] at hp
      rw [← (add.inj eq).2] at hq
      have h := swapped (by omega : s.len = t.len) (fun h => hn (congrArg (add 1) h))
        hi' ha hp hb hq (fun h => hne (congrArg (add 1) h))
      change add 1 c = t.core at hew
      by_cases h₁ : t.head = 1
      · rw [core_of_head h₁] at hew
        rw [hew]
        exact .first _ _
      have e : t = add t.head (c.tag t.head) := by
        have h₀ := tag_core t
        rw [← hew, tag_add, one_mul] at h₀
        exact h₀.symm
      by_contra ht₀
      obtain ⟨e₁, e₂, e₃⟩ := forced h h₁ hc (fun h => ht₀ (.later _ h)) e
      have hf : (front s).head = 1 := (e₃ (by omega)).trans (by rw [e₂, e₁])
      apply hm
      rw [← hf]
      cases s with
      | tip => simp [len] at hs; omega
      | add x s => exact Finset.mem_insert_of_mem (mem_entries.mpr (vertex_head s))

private def faces (s : Slat G) := (raw (one s)).support.erase (front s)
private def offered (s t : Slat G) := (faces s).filter (fun u => bd (one t) u ≠ 0)

private theorem facts {s u : Slat G} (hh : s.head = 1) (hu : u ∈ faces s) :
    s.Touches u ∧ u.head = 1 := by
  obtain ⟨hn, hu⟩ := Finset.mem_erase.mp hu
  refine ⟨meets hu, ?_⟩
  cases meets hu with
  | first => exact (hn rfl).elim
  | second | later => exact hh

private theorem capacity {s t : Slat G} (hd : 4 ≤ d) (hs : s.len = d) (ht : t.len = d)
    (hs' : s.head = 1) (ht' : t.head = 1) (hn : s ≠ t) (hi : d < (entries s).card) :
    (offered s t).card ≤ 2 := by
  have details {u} (hu : u ∈ offered s t) :
      s.Touches u ∧ u.head = 1 ∧ (u ≠ (front t).core → t.Touches u) := by
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hu
    obtain ⟨h, hh⟩ := facts hs' h
    refine ⟨h, hh, fun hne => ?_⟩
    rw [ordinary (by omega) ht' hh hne] at e
    exact meets (Finsupp.mem_support_iff.mpr e)
  obtain ⟨S, hS, hsub⟩ := shared (hs.trans ht.symm) hn
  by_contra! h
  have all : offered s t ⊆ S := by
    intro w hw
    obtain ⟨hws, hw₁, hw'⟩ := details hw
    apply hsub _ hws
    by_cases he : w = (front t).core
    · have hcard : 1 < ((offered s t).erase w).card := by
        rw [Finset.card_erase_of_mem hw]; omega
      obtain ⟨u, v, hu, hv, hne⟩ := Finset.one_lt_card_iff.mp hcard
      obtain ⟨hu₀, hu⟩ := Finset.mem_erase.mp hu
      obtain ⟨hv₀, hv⟩ := Finset.mem_erase.mp hv
      obtain ⟨hus, hu₁, hu'⟩ := details hu
      obtain ⟨hvs, hv₁, hv'⟩ := details hv
      exact no_third hd hs ht hs' ht' hn hi hus (hu' (by rwa [← he])) hu₁ hvs
        (hv' (by rwa [← he])) hv₁ hne hws hw₁ he
    exact hw' he
  exact h.not_ge ((Finset.card_le_card all).trans hS)

/-- In even degree at least four, a single fully distinct tuple forces
at least half the degree plus one terms having at most one repetition. -/
theorem lower_bound {z : Chain G} {s : Slat G} (hd : 4 ≤ d) (he : Even d)
    (hz : z ∈ Cycle G d) (hs : s ∈ z.support) (hi : d < (entries s).card) :
    d+2 ≤ 2 * (z.support.filter (count d)).card := by
  let T := z.support.filter (count d)
  have hs' : s ∈ T := Finset.mem_filter.mpr ⟨hs, hi.le⟩
  have data (t : Slat G) (ht : t ∈ z.support) : t.len = d ∧ t.head = 1 :=
    (Finsupp.mem_supported _ _).mp hz.1 ht
  obtain ⟨hsl, hsh⟩ := data s hs
  have hsub : faces s ⊆ (T.erase s).biUnion (offered s) := by
    intro w hw
    obtain ⟨hsw, hw₁⟩ := facts hsh hw
    have old := (Finset.mem_erase.mp hw).2
    have hn := OddFace.even he s hsl hsh hi w hw₁ (Finsupp.mem_support_iff.mp old)
    have hw' := (LowTarget.from_word hn).2
    have other : ∃ t ∈ z.support, t ≠ s ∧ bd (one t) w ≠ 0 := by
      by_contra! h
      have hc : bd z = 0 := hz.2
      rw [expand z, map_sum] at hc
      have hv := DFunLike.congr_fun hc w
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem s hs, map_smul,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hv
      · exact mul_ne_zero (Finsupp.mem_support_iff.mp hs) hn hv
      intro t ht hne
      rw [map_smul, Finsupp.smul_apply, h t ht hne, smul_zero]
    obtain ⟨t, ht, hne, hn'⟩ := other
    have ht' := (LowTarget.from_word hn').1
    have hm : t ∈ T := Finset.mem_filter.mpr ⟨ht, show d ≤ (entries t).card by omega⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_erase.mpr ⟨hne, hm⟩,
      Finset.mem_filter.mpr ⟨hw, hn'⟩⟩
  have cap (t : Slat G) (ht : t ∈ T.erase s) : (offered s t).card ≤ 2 := by
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨hl, hh⟩ := data t (Finset.mem_filter.mp ht).1
    exact capacity hd hsl hl hsh hh hne.symm hi
  have h := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum cap))
  rw [Finset.sum_const, Finset.card_erase_of_mem hs', smul_eq_mul] at h
  have hc := (raw_distinct s).2 (hsl.trans_lt hi) (by omega)
  have hs₀ : (raw (one s)).support ⊆ insert (front s) (faces s) := by
    intro t ht
    by_cases h : t = front s
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, ht⟩)
  have := hc.trans ((Finset.card_le_card hs₀).trans (Finset.card_insert_le ..))
  change d+2 ≤ 2 * T.card
  omega

#print axioms lower_bound

end SixPoint.EvenFaces
