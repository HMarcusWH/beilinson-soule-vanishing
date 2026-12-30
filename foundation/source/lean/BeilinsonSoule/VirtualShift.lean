module

public import BeilinsonSoule.PathTurns

/-!
The connecting comparison of VIRTUAL-CHARACTERS.md. Use direct sums over
degrees, with differentials and contractions on those sums. The exactness
of the graph coefficient sequence and its geometric interpretation are
separate. No multiplication or commutation assumptions on the contractions
are needed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.VirtualShift

variable {A R E B : Type*}
  [AddCommGroup A] [AddCommGroup R] [AddCommGroup E] [AddCommGroup B]

structure TwoStep (A R E B : Type*) [AddCommGroup A] [AddCommGroup R]
    [AddCommGroup E] [AddCommGroup B] where
  a : A →+ A
  r : R →+ R
  e : E →+ E
  b : B →+ B
  i : A →+ R
  f : R →+ E
  p : E →+ B
  h : R →+ R
  k : E →+ E
  rr : ∀ x, r (r x) = 0
  ee : ∀ x, e (e x) = 0
  ci : ∀ x, r (i x) = i (a x)
  cf : ∀ x, e (f x) = f (r x)
  cp : ∀ x, b (p x) = p (e x)
  inj : Function.Injective i
  sur : Function.Surjective p
  midR : ∀ x, f x = 0 ↔ ∃ y, i y = x
  midE : ∀ x, p x = 0 ↔ ∃ y, f y = x
  hr : ∀ x, r (h x) + h (r x) = x
  ke : ∀ x, e (k x) + k (e x) = x

namespace TwoStep

variable (S : TwoStep A R E B)

theorem fi (x : A) : S.f (S.i x) = 0 :=
  (S.midR _).mpr ⟨_,rfl⟩

theorem pf (x : R) : S.p (S.f x) = 0 :=
  (S.midE _).mpr ⟨_,rfl⟩

theorem aa (x : A) : S.a (S.a x) = 0 := by
  apply S.inj
  rw [← S.ci, ← S.ci, S.rr, map_zero]

theorem bb (x : B) : S.b (S.b x) = 0 := by
  obtain ⟨w,rfl⟩ := S.sur x
  rw [S.cp, S.cp, S.ee, map_zero]

def link (x : A) (y : B) : Prop :=
  ∃ (v : R) (w : E), S.r v = S.i x ∧ S.e w = S.f v ∧ S.p w = y

def shift : A →+ B := S.p.comp (S.k.comp (S.f.comp (S.h.comp S.i)))

theorem lift {x : A} (hx : S.a x = 0) : S.link x (S.shift x) := by
  have hr : S.r (S.h (S.i x)) = S.i x := by
    simpa [S.ci,hx] using S.hr (S.i x)
  have he : S.e (S.k (S.f (S.h (S.i x)))) = S.f (S.h (S.i x)) := by
    simpa [S.cf,hr,S.fi] using S.ke (S.f (S.h (S.i x)))
  exact ⟨_,_,hr,he,rfl⟩

theorem closed {x : A} (hx : S.a x = 0) : S.b (S.shift x) = 0 := by
  obtain ⟨v,w,_,ew,hw⟩ := S.lift hx
  rw [← hw, S.cp, ew, S.pf]

theorem pull {y : B} (hy : S.b y = 0) : ∃ x, S.a x = 0 ∧ S.link x y := by
  obtain ⟨w,rfl⟩ := S.sur y
  rw [S.cp] at hy
  obtain ⟨v,hv⟩ := (S.midE _).mp hy
  have h : S.f (S.r v) = 0 := by rw [← S.cf,hv,S.ee]
  obtain ⟨x,hx⟩ := (S.midR _).mp h
  refine ⟨x, S.inj ?_, v,w,hx.symm,hv.symm,rfl⟩
  rw [← S.ci,hx,S.rr,map_zero]

theorem link_sub {x y : A} {z t : B} (u : S.link x z) (v : S.link y t) :
    S.link (x-y) (z-t) := by
  obtain ⟨a,b,ha,hb,hc⟩ := u
  obtain ⟨c,d,hd,he,hf⟩ := v
  exact ⟨a-c,b-d,by rw [map_sub,map_sub,ha,hd],
    by rw [map_sub,map_sub,hb,he],by rw [map_sub,hc,hf]⟩

theorem exact_iff {x : A} {y : B} (L : S.link x y) :
    (∃ u, S.a u = x) ↔ (∃ t, S.b t = y) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := L
  constructor
  · rintro ⟨u,rfl⟩
    have z : S.r (v-S.i u) = 0 := by rw [map_sub,S.ci,hv,sub_self]
    let t := S.h (v-S.i u)
    have ht : S.r t = v-S.i u := by simpa only [z,map_zero,add_zero] using S.hr (v-S.i u)
    have e : S.e (w-S.f t) = 0 := by
      rw [map_sub,S.cf,ht,map_sub,S.fi,sub_zero,hw,sub_self]
    have hk : S.e (S.k (w-S.f t)) = w-S.f t := by
      simpa [e] using S.ke (w-S.f t)
    exact ⟨S.p (S.k (w-S.f t)),by rw [S.cp,hk,map_sub,S.pf,sub_zero]⟩
  · rintro ⟨t,ht⟩
    obtain ⟨u,rfl⟩ := S.sur t
    rw [S.cp] at ht
    have g : S.p (w-S.e u) = 0 := by rw [map_sub,ht,sub_self]
    obtain ⟨r,hr⟩ := (S.midE _).mp g
    have l : S.f (v-S.r r) = 0 := by
      rw [map_sub,← S.cf,hr,map_sub,S.ee,sub_zero,hw,sub_self]
    obtain ⟨a,ha⟩ := (S.midR _).mp l
    exact ⟨a,S.inj (by rw [← S.ci,ha,map_sub,S.rr,sub_zero,hv])⟩

theorem detects {x : A} (hx : S.a x = 0) :
    (∃ u, S.a u = x) ↔ (∃ t, S.b t = S.shift x) :=
  S.exact_iff (S.lift hx)

theorem covers {y : B} (hy : S.b y = 0) :
    ∃ x, S.a x = 0 ∧ ∃ t, S.b t = y - S.shift x := by
  obtain ⟨x,hx,h⟩ := S.pull hy
  exact ⟨x,hx,(S.exact_iff (S.link_sub h (S.lift hx))).mp
      ⟨0,by rw [map_zero, sub_self]⟩⟩

end TwoStep

open PathTurns

variable {α : Type*}

/-- The traversal sign changes at each letter, and old letters also
change the sign from transport of the old negative cycle. -/
def scan (v : A) : List (Letter α) → A
  | [] => 0
  | none :: t => -scan v t
  | some none :: t => (v+v) - scan v t
  | some (some _) :: t => -scan (-v) t

theorem winding (v : A) (w : List (Letter α)) :
    scan v w = (2 * turns w) • v := by
  induction w generalizing v with
  | nil => simp [scan, turns]
  | cons a t ih =>
    match a with
    | none => simp [scan,turns,ih]
    | some none =>
      rw [scan,ih,turns,mul_sub,mul_one,sub_smul]
      rw [two_smul]
    | some (some _) => simp [scan,turns,ih]

end BeilinsonSoule.VirtualShift
