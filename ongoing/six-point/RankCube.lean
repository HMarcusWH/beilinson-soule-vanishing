import RankLadder
import RankDifferences
import RankPrism

/-!
A mixed difference of a top row equals a test on the commuting subgroup. At each step a prism absorbs one mark.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {D : Subgroup G} {I : Set G} {A : List (V × V)} {z : Chain G}

inductive AxisBox (B : Design G V) (D : Subgroup G) : List (V × V) → Prop
  | nil : AxisBox B D []
  | side {x y : V} {A : List (V × V)} {a : G} :
      AxisBox B D A → a ∈ D → B.act a y = x →
      (∀ K, corner A K → move B a K = K) → AxisBox B D ((x,y)::A)

def Quiet (B : Design G V) (I : Set G) (A : List (V × V)) :=
  ∀ b ∈ I, ∀ K, corner A K → move B b K = K

theorem cube_difference {x y : V} {a : G} (hn : Natural B g) (hq : Quiet B I ((x,y)::A))
    (hf : ∀ b ∈ I, b*a = a*b) (hz : raw z ∈ rel I)
    (hy : B.act a y = x) (hb : ∀ K, corner A K → move B a K = K)
    (hk : corner A L) :
    g (x::L) z - g (y::L) z = 0 - g (x::L) (raw (tube a z)) := by
  have ht := hn a (y::L) z
  rw [show move B a (y::L) = x::L from congrArg₂ List.cons hy (hb _ hk)] at ht
  have hh : g (x::L) (tube a (raw z)) = 0 := by
    refine fixed_set ?_ (tube_rel hf hz)
    intro b hb' w
    have hc := hn b (x::L) w
    rwa [hq b hb' _ ⟨x,L,rfl,.inl rfl,hk⟩] at hc
  rw [tube_raw,map_sub,map_sub,hh,ht]
  abel

theorem cube_zero (hc : ∀ a ∈ D, ∀ b ∈ D, a*b = b*a)
    (ht : Ladder B f p q g) (hf : Kills D (p+q) f) (ha : AxisBox B D A)
    (hl : ∀ L, corner A L → Full B p L)
    (hi : I ⊆ D) (hq : Quiet B I A) (hz : z ∈ Degree G q) (hr : raw z ∈ rel I) :
    variation (fun K => g K z) A = 0 := by
  induction ht generalizing A I z with
  | start d hf' =>
    have hlen := (corner_length (corner_first A)).symm.trans (hl _ (corner_first A)).2
    have he := List.length_eq_zero_iff.mp hlen
    subst A
    rw [variation,initial,ite_eq_left rfl]
    rw [zero_add] at hf
    exact hf z hz (rel_set hi hr)
  | @next p q h g ht hn hs he ih =>
    cases ha with
    | nil =>
      have hh := (hl [] rfl).2
      simp at hh
    | @side x y A a hA ha hy hb =>
      have comm : ∀ b ∈ I, b*a = a*b := fun b h => hc b (hi h) a ha
      have hh : ∀ L, corner A L → Full B p L := fun K hk =>
        sub_full (hl (x::K) ⟨x,K,rfl,.inl rfl,hk⟩) (List.sublist_cons_self _ _) rfl
      have he' : Quiet B (insert a I) A := by
        intro b h K hk
        rcases h with rfl|h
        · exact hb _ hk
        exact (List.cons.inj (hq b h _ ⟨x,K,rfl,.inl rfl,hk⟩)).2
      have hm : tube a z ∈ Degree G (q+1) := prism_mem _ _ hz
      have ho := ih (by rwa [show p+(q+1)=p+1+q by omega])
        hA hh (Set.insert_subset ha hi) he' hm (tube_extends comm hr)
      rw [variation,← variation_sub]
      refine Eq.trans (variation_congr (h := fun K => 0 -
        faces (fun J => h J (tube a z)) (x::K)) ?_) ?_
      · intro K hk
        rw [cube_difference hn hq comm hr hy hb hk,
          he _ (hl _ ⟨x,K,rfl,.inl rfl,hk⟩) _ hm,faces_at]
      rw [variation_sub,variation_cone,ho,variation_zero (h := fun _ => 0) (fun _ _ => rfl),sub_zero]

theorem cube_top (hc : ∀ a ∈ D, ∀ b ∈ D, a*b = b*a)
    (ht : Ladder B f d 0 g) (hf : Kills D d f) (ha : AxisBox B D A)
    (hl : ∀ L, corner A L → Full B d L) (v : V)
    (hz : z ∈ Degree G 0) :
    variation (fun K => faces g (v::K) z) A = 0 := by
  have hh := cube_zero hc ht (by simpa using hf) ha hl (Set.empty_subset _)
    (fun _ h => by contradiction) hz (by rw [raw_zero hz];exact (rel _).zero_mem)
  simp_rw [faces_at]
  rw [variation_cone]
  exact hh

#print axioms cube_difference
#print axioms cube_zero
#print axioms cube_top

end WeightProof.Frame
