module

public import BeilinsonSoule.CoverLift

/-!
Comparison in degree one of a locally exact complex with a two-term
Čech problem. The horizontal splitting is proved from partitions.
All existence conditions on intersections are displayed separately.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Cover

open Finset

variable {I W A B S : Type*} [Fintype I] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup S] [Module ℚ S]

structure Data (I W A B S : Type*) [Fintype I] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup S] [Module ℚ S] where
  six : Rows I W
  five : Rows I A
  four : Rows I B
  space : Rows I S
  p5 : Partition five
  p4 : Partition four
  boundary : W →ₗ[ℚ] A
  face : A →ₗ[ℚ] B
  value : B →ₗ[ℚ] S
  mem6 : ∀ i w, w ∈ six i → boundary w ∈ five i
  mem5 : ∀ i a, a ∈ five i → face a ∈ four i
  mem4 : ∀ i b, b ∈ four i → value b ∈ space i
  zero6 : ∀ w, face (boundary w) = 0
  zero5 : ∀ a, value (face a) = 0
  local5 : ∀ i a, a ∈ five i → face a = 0 → ∃ w ∈ six i, boundary w = a
  pair4 : ∀ i j b, b ∈ four i ⊓ four j → value b = 0 →
    ∃ a, a ∈ five i ⊓ five j ∧ face a = b
  onto : ∀ i j k s, s ∈ space i ⊓ space j ⊓ space k →
    ∃ b, b ∈ four i ⊓ four j ⊓ four k ∧ value b = s

namespace Data

variable (D : Data I W A B S)

def Bounds (a : I → A) :=
  ∃ w : I → W, (∀ i, w i ∈ D.six i) ∧ ∑ i, D.boundary (w i) = ∑ i, a i

def Relates (a : I → A) (b : I → I → B) :=
  (∀ i, a i ∈ D.five i) ∧ Pairs D.four b ∧ ∀ i, ∑ j, b i j = D.face (a i)

theorem to_flow (a : I → A) (ha : ∀ i, a i ∈ D.five i) (h : D.face (∑ i, a i) = 0) :
    ∃ b, D.Relates a b ∧ Cycle D.space (fun i j => D.value (b i j)) := by
  rw [map_sum] at h
  obtain ⟨b,hb,eq⟩ := D.p4.vertices _ (fun i => D.mem5 _ _ (ha i)) h
  refine ⟨b,⟨ha,hb,eq⟩,hb.image D.value D.mem4,?_⟩
  intro i
  dsimp only
  rw [← map_sum,eq,D.zero5]

theorem from_flow (s : I → I → S) (h : Cycle D.space s) :
    ∃ a b, D.Relates a b ∧ (∀ i j, D.value (b i j) = s i j) ∧ D.face (∑ i, a i) = 0 := by
  have pair (i j : I) := D.onto i j j (s i j)
    ⟨h.1.onPair i j,(h.1.onPair i j).2⟩
  obtain ⟨b,hb,val⟩ := h.1.lift D.four D.value (by
    intro i j
    obtain ⟨v,hv,he⟩ := pair i j
    exact ⟨v,hv.1,he⟩)
  have lift (i : I) : ∃ a, a ∈ D.five i ∧ D.face a = ∑ j, b i j := by
    have mem : ∑ j, b i j ∈ D.four i :=
      Submodule.sum_mem _ (fun j _ => (hb.onPair i j).1)
    have z : D.value (∑ j, b i j) = 0 := by simp only [map_sum,val,h.2]
    obtain ⟨a,ha,he⟩ := D.pair4 i i _ ⟨mem,mem⟩ z
    exact ⟨a,ha.1,he⟩
  choose a ha he using lift
  refine ⟨a,b,⟨ha,hb,fun i => (he i).symm⟩,val,?_⟩
  simp only [map_sum,he,hb.sum_zero]

theorem triangles {a : I → A} {b : I → I → B} (h : D.Relates a b) (w : D.Bounds a) :
    Filled D.space (fun i j => D.value (b i j)) := by
  obtain ⟨w,hw,eq⟩ := w
  have p := D.p5.vertices (fun i => a i - D.boundary (w i))
    (fun i => (D.five i).sub_mem (h.1 i) (D.mem6 _ _ (hw i)))
    (by rw [sum_sub_distrib,eq,sub_self])
  obtain ⟨x,hx,div⟩ := p
  have z : Cycle D.four (fun i j => b i j - D.face (x i j)) := by
    refine ⟨h.2.1.sub (hx.image D.face D.mem5),?_⟩
    intro i
    rw [sum_sub_distrib,h.2.2,← map_sum,div,map_sub,D.zero6,sub_zero,sub_self]
  obtain ⟨c,hc,row⟩ := D.p4.edges z
  refine ⟨_,hc.image D.value D.mem4,?_⟩
  intro i j
  dsimp only
  rw [← map_sum,row,map_sub,D.zero5,sub_zero]

theorem reconstruct {a : I → A} {b : I → I → B} (h : D.Relates a b)
    (fill : Filled D.space (fun i j => D.value (b i j))) : D.Bounds a := by
  obtain ⟨c,hc,row⟩ := fill
  obtain ⟨t,ht,et⟩ := hc.lift D.four D.value fun i j k => D.onto i j k _ (hc.onTriple i j k)
  have q := h.2.1.sub ht.cycle.1
  obtain ⟨v,hv,ev⟩ := q.lift D.five D.face (by
    intro i j
    apply D.pair4 i j _ (q.onPair i j)
    rw [map_sub,map_sum]
    simp only [et,row,sub_self])
  have ker (i : I) : D.face (a i - ∑ j, v i j) = 0 := by
    rw [map_sub,map_sum]
    simp only [ev,sum_sub_distrib,h.2.2,ht.cycle.2,sub_zero,sub_self]
  have support (i : I) : a i - ∑ j, v i j ∈ D.five i := by
    exact (D.five i).sub_mem (h.1 _) (Submodule.sum_mem _ (fun j _ => (hv.onPair i j).1))
  choose w hw eq using fun i => D.local5 i _ (support i) (ker i)
  exact ⟨w,hw,by simp only [eq,sum_sub_distrib,hv.sum_zero,sub_zero]⟩

theorem single {a : I → A} {b : I → I → B} (h : D.Relates a b) :
    D.Bounds a ↔ Filled D.space (fun i j => D.value (b i j)) :=
  ⟨D.triangles h,D.reconstruct h⟩

theorem all_iff :
    (∀ a, (∀ i, a i ∈ D.five i) → D.face (∑ i, a i) = 0 → D.Bounds a) ↔
      (∀ s, Cycle D.space s → Filled D.space s) := by
  constructor
  · intro hyp s hs
    obtain ⟨a,b,h,val,c⟩ := D.from_flow s hs
    have t := D.triangles h (hyp _ h.1 c)
    simpa only [val] using t
  · intro hyp a ha c
    obtain ⟨b,h,z⟩ := D.to_flow a ha c
    exact D.reconstruct h (hyp _ z)

end Data
end BeilinsonSoule.Cover
