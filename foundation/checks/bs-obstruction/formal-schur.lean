import IntegralCoordinates
import CompressionLayers
import Completion
namespace RE2.Compression.Submitted
open RE2.Boardman RE2.Boardman.QuotientLayers RE2.Compression.Coordinates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev X := (Pair (Pair Int Int) (Pair Int Int))
abbrev Y := (Pair Int Int)

def FX (n s : Int) : Subgroup X where
  mem x := (((level 3 0 0 n < s → x.a.a = 0) ∧ (level 0 0 0 n < s → x.a.b = 0)) ∧ ((level 3 0 0 n < s → x.b.a = 0) ∧ (level 3 0 0 n < s → x.b.b = 0)))
  closed := ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩,fun {x y} hu hv => ⟨⟨fun e => show x.a.a - y.a.a = 0 from by rw [hu.1.1 e, hv.1.1 e]; rfl, fun e => show x.a.b - y.a.b = 0 from by rw [hu.1.2 e, hv.1.2 e]; rfl⟩, ⟨fun e => show x.b.a - y.b.a = 0 from by rw [hu.2.1 e, hv.2.1 e]; rfl, fun e => show x.b.b - y.b.b = 0 from by rw [hu.2.2 e, hv.2.2 e]; rfl⟩⟩⟩

theorem monoX (n : Int) {s t : Int} {x : X} (h : s ≤ t) (hu : (FX n t).mem x) :
    (FX n s).mem x := ⟨⟨fun e => hu.1.1 (Int.lt_of_lt_of_le e h), fun e => hu.1.2 (Int.lt_of_lt_of_le e h)⟩, ⟨fun e => hu.2.1 (Int.lt_of_lt_of_le e h), fun e => hu.2.2 (Int.lt_of_lt_of_le e h)⟩⟩

theorem topX (n : Int) : ∀ x, (FX n ((max ((max (level 3 0 0 n) (level 0 0 0 n))) ((max (level 3 0 0 n) (level 3 0 0 n)))) + 1)).mem x → x = 0 := by
  intro x hx
  try simp only [pairEq, a_zero, b_zero]
  exact ⟨⟨hx.1.1 (by omega), hx.1.2 (by omega)⟩, ⟨hx.2.1 (by omega), hx.2.2 (by omega)⟩⟩

def FY (n s : Int) : Subgroup Y where
  mem x := ((level 0 0 0 n < s → x.a = 0) ∧ (level 3 0 0 n < s → x.b = 0))
  closed := ⟨⟨fun _ => rfl, fun _ => rfl⟩,fun {x y} hu hv => ⟨fun e => show x.a - y.a = 0 from by rw [hu.1 e, hv.1 e]; rfl, fun e => show x.b - y.b = 0 from by rw [hu.2 e, hv.2 e]; rfl⟩⟩

theorem monoY (n : Int) {s t : Int} {x : Y} (h : s ≤ t) (hu : (FY n t).mem x) :
    (FY n s).mem x := ⟨fun e => hu.1 (Int.lt_of_lt_of_le e h), fun e => hu.2 (Int.lt_of_lt_of_le e h)⟩

theorem topY (n : Int) : ∀ x, (FY n ((max (level 0 0 0 n) (level 3 0 0 n)) + 1)).mem x → x = 0 := by
  intro x hx
  try simp only [pairEq, a_zero, b_zero]
  exact ⟨hx.1 (by omega), hx.2 (by omega)⟩
def dX (x : X) : X := ⟨⟨0, 0⟩, ⟨x.a.a + (-36)*x.a.b, 36*x.a.b⟩⟩

theorem filt_dX (n : Int) {s : Int} {x : X} (hx : (FX n s).mem x) :
    (FX n s).mem (dX x) := ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun e => show x.a.a + (-36)*x.a.b = 0 from by rw [keep hx.1.1 e (by decide), keep hx.1.2 e (by decide)] <;> rfl, fun e => show 36*x.a.b = 0 from by rw [keep hx.1.2 e (by decide)] <;> rfl⟩⟩
theorem lin_dX : Linear dX := ⟨rfl,fun x y => (by simp only [dX, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩
def dY (x : Y) : Y := ⟨0, 36*x.a⟩

theorem filt_dY (n : Int) {s : Int} {x : Y} (hx : (FY n s).mem x) :
    (FY n s).mem (dY x) := ⟨fun _ => rfl, fun e => show 36*x.a = 0 from by rw [keep hx.1 e (by decide)] <;> rfl⟩
theorem lin_dY : Linear dY := ⟨rfl,fun x y => (by simp only [dY, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩
def project (x : X) : Y := ⟨x.a.b, x.b.b⟩

theorem filt_project (n : Int) {s : Int} {x : X} (hx : (FX n s).mem x) :
    (FY n s).mem (project x) := ⟨fun e => show x.a.b = 0 from by rw [keep hx.1.2 e (by decide)] <;> rfl, fun e => show x.b.b = 0 from by rw [keep hx.2.2 e (by decide)] <;> rfl⟩
theorem lin_project : Linear project := ⟨rfl,fun x y => (by simp only [project, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩
def embed (x : Y) : X := ⟨⟨36*x.a, x.a⟩, ⟨0, x.b⟩⟩

theorem filt_embed (n : Int) {s : Int} {x : Y} (hx : (FY n s).mem x) :
    (FX n s).mem (embed x) := ⟨⟨fun e => show 36*x.a = 0 from by rw [keep hx.1 e (by decide)] <;> rfl, fun e => show x.a = 0 from by rw [keep hx.1 e (by decide)] <;> rfl⟩, ⟨fun _ => rfl, fun e => show x.b = 0 from by rw [keep hx.2 e (by decide)] <;> rfl⟩⟩
theorem lin_embed : Linear embed := ⟨rfl,fun x y => (by simp only [embed, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩
def hom (x : X) : X := ⟨⟨x.b.a, 0⟩, ⟨0, 0⟩⟩

theorem filt_hom (n : Int) {s : Int} {x : X} (hx : (FX n s).mem x) :
    (FX n s).mem (hom x) := ⟨⟨fun e => show x.b.a = 0 from by rw [keep hx.2.1 e (by decide)] <;> rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
theorem lin_hom : Linear hom := ⟨rfl,fun x y => (by simp only [hom, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩

def CX (n : Int) : FilteredComplex X where
  d := dX
  F := FX n
  linear := lin_dX
  mono := @monoX n
  filtered := @filt_dX n
  square x := (by simp only [dX, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))

def CY (n : Int) : FilteredComplex Y where
  d := dY
  F := FY n
  linear := lin_dY
  mono := @monoY n
  filtered := @filt_dY n
  square x := (by simp only [dY, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))

def contract (n : Int) : FilteredContraction (CX n) (CY n) where
  p := ⟨project, lin_project, @filt_project n, fun x =>
    (by simp only [CX, CY, project, dX, dY, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩
  i := ⟨embed, lin_embed, @filt_embed n, fun x =>
    (by simp only [CX, CY, embed, dX, dY, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))⟩
  h := hom
  linear := lin_hom
  filtered := @filt_hom n
  split y := (by simp only [project, embed, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))
  homotopy x := (by simp only [CX, project, embed, dX, hom, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))

def reduction : FilteredContraction (CX 0) (CY 0) := (contract 0)
theorem marked (s t : Int) (a b : Multiplier reduction.p.f) :
    let L := reduction.leftLayer s t b
    let T := reduction.rightLayer s t b
    ∃ e : AddIso L.Mod T.Mod, (∀ x, e.toFun (L.cls x) = T.cls (reduction.p.f x)) ∧
      image (image (image ((CX 0).F t).mem a.src) L.cls) e.toFun =
        image (image (image ((CX 0).F t).mem reduction.p.f) a.dst) T.cls :=
  reduction.layers s t a b

def transport : CoupleIso (CX 0).couple (CY 0).couple := reduction.iso
theorem pageIso (s : Int) (r : Nat) :
    Nonempty (AddIso (Page (CX 0).couple s r).Class (Page (CY 0).couple s r).Class) :=
  ⟨transport.page s r⟩
theorem derivedIso (s : Int) :
    Nonempty (AddIso (RE (CX 0).couple s).Class (RE (CY 0).couple s).Class) :=
  ⟨transport.derived s⟩
theorem wholeIso :
    Nonempty (AddIso (Whole.W (CX 0).couple) (Whole.W (CY 0).couple)) :=
  ⟨transport.whole⟩
theorem receive {T : Type} [Group T] (G : (CY 0).couple.Target T)
    (cond : (CY 0).couple.Conditional G)
    (re : (CY 0).couple.REZero) (w : (CY 0).couple.WZero) :
    (CX 0).couple.Strong ((CY 0).couple.Filtration G) :=
  transport.symm.transferStrong G cond re w

def original (x : (Pair Int Int)) : (Pair Int Int) := ⟨x.a + (-36)*x.b, 36*x.b⟩
def u (x : (Pair Int Int)) : (Pair Int Int) := ⟨x.a, x.b⟩
def v (x : (Pair Int Int)) : (Pair Int Int) := ⟨x.a + 36*x.b, x.b⟩
def ui (x : (Pair Int Int)) : (Pair Int Int) := ⟨x.a, x.b⟩
def vi (x : (Pair Int Int)) : (Pair Int Int) := ⟨x.a + (-36)*x.b, x.b⟩
def diagonal (x : (Pair Int Int)) : (Pair Int Int) := ⟨x.a, 36*x.b⟩
theorem inv_u (x : (Pair Int Int)) : u (ui x) = x := (by simp only [u, ui, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))
theorem inv_ui (x : (Pair Int Int)) : ui (u x) = x := (by simp only [ui, u, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))
theorem inv_v (x : (Pair Int Int)) : v (vi x) = x := (by simp only [v, vi, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))
theorem inv_vi (x : (Pair Int Int)) : vi (v x) = x := (by simp only [vi, v, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))
theorem smithForm (x : (Pair Int Int)) : u (original (v x)) = diagonal x := (by simp only [u, v, original, diagonal, X, Y, pairEq, a_sub, b_sub, a_zero, b_zero] <;> (repeat' apply And.intro) <;> (first | rfl | trivial | omega))

def separate (x : (Pair Int Int)) : Int := x.b
theorem obstruction (x : (Pair Int Int)) : original x ≠ ⟨0, 1⟩ := by
  intro h
  have t : separate (original x) = 36 * (x.b) := by
    simp only [separate, original] <;> (first | rfl | omega)
  rw [h] at t
  simp only [separate] at t
  omega
end RE2.Compression.Submitted
