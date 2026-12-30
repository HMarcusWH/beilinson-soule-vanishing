module

public import BeilinsonSoule.AnglePeriod

/-!
Symmetrizing the three directions of a pair splitting. The twelve signed
terms in `Faces` are the four three-term expansions on a five-list of low
lines whose first four labels have zero sum.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Angle

open Finset

theorem interpolate {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : ι → V) (b : ι → ℚ)
    (h : ∀ s : Finset ι, ∃ l : V →ₗ[ℚ] ℚ, ∀ i ∈ s, l (v i) = b i) :
    ∃ l : V →ₗ[ℚ] ℚ, ∀ i, l (v i) = b i := by
  let f := Finsupp.linearCombination ℚ v
  let g := Finsupp.linearCombination ℚ b
  have ker (x : ι →₀ ℚ) (hx : f x = 0) : g x = 0 := by
    obtain ⟨l,hl⟩ := h x.support
    suffices g x = l (f x) by rw [this,hx,map_zero]
    simp only [f,g,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact sum_congr rfl fun i hi => by rw [hl i hi]
  have onto : Function.Surjective f.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  obtain ⟨l,hl⟩ := (g.comp s).exists_extend
  have eg (x : ι →₀ ℚ) : l (f x) = g x := by
    have e : l (f x) = g (s (f.rangeRestrict x)) :=
      DFunLike.congr_fun hl (f.rangeRestrict x)
    rw [e,← sub_eq_zero,← map_sub]
    apply ker
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))
  exact ⟨l,fun i => by simpa [f,g] using eg (Finsupp.single i 1)⟩

variable {T : Type*} [AddCommGroup T]

def row (v : T × T × T) : T × T →₀ ℚ :=
  let (x,y,t) := v
  Finsupp.single (x,t+y) 1 - Finsupp.single (x,t-y) 1 -
    (Finsupp.single (y,t+x) 1 - Finsupp.single (y,t-x) 1)

def readRow (l : (T × T →₀ ℚ) →ₗ[ℚ] ℚ) (x t : T) := l (Finsupp.single (x,t) 1)

theorem evalRow (l : (T × T →₀ ℚ) →ₗ[ℚ] ℚ) (x y t : T) :
    l (row (x,y,t)) = grad (readRow l) x y t := by
  simp [row,grad,diff,readRow]

def even (g : T → T → ℚ) (x t : T) := (g x t + g x (-t)) / 2

theorem evenGrad (g : T → T → ℚ) (x y t : T) :
    grad (even g) x y t = (grad g x y t - grad g x y (-t)) / 2 := by
  simp only [grad,diff,even,neg_add_rev,sub_eq_add_neg,neg_neg]
  simp only [add_comm,add_assoc,add_left_comm]
  ring

theorem integrate {J : T → T → T → ℚ} (h : Closed J)
    (odd : ∀ x y t, J x y (-t) = -J x y t) :
    ∃ g, ∀ x y t, grad g x y t = J x y t := by
  classical
  let b (a : T × T × T) := J a.1 a.2.1 a.2.2
  suffices loc : ∀ s : Finset (T × T × T),
      ∃ l : (T × T →₀ ℚ) →ₗ[ℚ] ℚ, ∀ i ∈ s, l (row i) = b i by
    obtain ⟨l,hl⟩ := interpolate row b loc
    refine ⟨readRow l,fun x y t => ?_⟩
    rw [← evalRow,hl]
  intro s
  obtain ⟨g,hg⟩ := finitePeriods h (s.image fun a => a.2.2)
  let l := Finsupp.linearCombination ℚ (Function.uncurry (even g))
  have read : readRow l = even g := by
    funext x t
    simp [readRow,l]
  refine ⟨l, ?_⟩
  rintro ⟨x,y,t⟩ hi
  rw [evalRow,read,evenGrad]
  have ep : t + t ∈ period (J - grad g) := hg t (mem_image_of_mem _ hi)
  have e := ep x y (-t)
  rw [← add_assoc,neg_add_cancel,zero_add] at e
  simp only [Pi.sub_apply,odd] at e
  change _ = J x y t
  linarith

abbrev Tr (T : Type*) := T → T → T → ℚ

def skew (H : Tr T) (x y z : T) := H x y z - H y x z

def face (H : Tr T) (x y z w : T) :=
  H x y (w-z) - H x z (w-y) + H x w (z-y)

def Faces (H : Tr T) : Prop :=
  ∀ x y z w, face H x y z w - face H y x z w + face H z x y w - face H w x y z = 0

structure Parity (H : Tr T) : Prop where
  first : ∀ x y z, H (-x) y z = -H x y z
  second : ∀ x y z, H x (-y) z = -H x y z
  third : ∀ x y z, H x y (-z) = -H x y z

theorem closedSkew {H : Tr T} (p : Parity H) (h : Faces H) : Closed (skew H) := by
  intro x y z w
  have a := h x y z w
  have b := h x y z (-w)
  unfold face at a b
  rw [show -w-z = -(w+z) by abel,
      show -w-y = -(w+y) by abel,
      show -w-x = -(w+x) by abel] at b
  simp only [p.third,p.first,p.second] at b
  unfold diff skew
  linarith

def gauge (g : T → T → ℚ) (x y z : T) :=
  g x (y+z) - g x (y-z)

def norm (g : T → T → ℚ) (x t : T) := (even g x t - even g (-x) t)/2

theorem norm_even (g : T → T → ℚ) (x t : T) : norm g x (-t) = norm g x t := by
  simp only [norm,even,neg_neg]
  ring

theorem norm_odd (g : T → T → ℚ) (x t : T) : norm g (-x) t = -norm g x t := by
  simp only [norm,neg_neg]
  ring

theorem symmNorm (g : T → T → ℚ) (x y z : T) :
    gauge (norm g) x y z = gauge (norm g) x z y := by
  unfold gauge
  rw [add_comm y z,← neg_sub z y,norm_even]

theorem parityNorm (g : T → T → ℚ) : Parity (gauge (norm g)) := by
  constructor
  · intro x y z
    simp only [gauge,norm_odd]
    abel
  · intro x y z
    rw [symmNorm g x (-y) z,symmNorm g x y z]
    simp only [gauge,← sub_eq_add_neg,sub_neg_eq_add]
    abel
  · intro x y z
    simp only [gauge,← sub_eq_add_neg,sub_neg_eq_add]
    abel

theorem normalize {J : Tr T} (p : Parity J) {g : T → T → ℚ}
    (h : ∀ x y t, grad g x y t = J x y t) :
    ∀ x y t, skew (gauge (norm g)) x y t = J x y t := by
  have he (x y t : T) : grad (even g) x y t = J x y t := by
    rw [evenGrad,h,h,p.third]
    ring
  intro x y t
  rw [skew,symmNorm g x y t,symmNorm g y x t]
  have e := he x y t
  have a := he (-x) y t
  have b := he x (-y) t
  have c := he (-x) (-y) t
  simp only [grad,diff,p.first,p.second,← sub_eq_add_neg,sub_neg_eq_add] at e a b c
  simp only [gauge,norm]
  linarith

theorem symmetrize {H : Tr T} (p : Parity H) (s : ∀ x y z, H x y z = H x z y)
    (h : Faces H) :
    ∃ g : T → T → ℚ, (∀ x t, g x (-t) = g x t) ∧ (∀ x t, g (-x) t = -g x t) ∧
      Parity (H - gauge g) ∧
      (∀ x y z, (H - gauge g) x y z = (H - gauge g) y x z) ∧
      (∀ x y z, (H - gauge g) x y z = (H - gauge g) x z y) := by
  have q : Parity (skew H) := by
    constructor <;> intro x y z <;> simp only [skew,p.first,p.second,p.third] <;> abel
  obtain ⟨g,hg⟩ := integrate (closedSkew p h) q.third
  refine ⟨norm g,norm_even g,norm_odd g,?_,?_,?_⟩
  · have a := parityNorm g
    constructor <;> intro x y z <;>
      simp only [Pi.sub_apply,p.first,p.second,p.third,a.first,a.second,a.third] <;> abel
  · intro x y z
    have e := normalize q hg x y z
    unfold skew at e
    simp only [Pi.sub_apply]
    linarith
  · intro x y z
    simp only [Pi.sub_apply]
    rw [s x y z,symmNorm g x y z]

end BeilinsonSoule.Angle
