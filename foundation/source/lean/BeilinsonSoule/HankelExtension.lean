module

public import BeilinsonSoule.HankelFlat
public import BeilinsonSoule.HankelCutoff

/-!
A finite system for the extension problem at any proposed rank.
The sample is a function for convenience. Every predicate on the
sample reads only words of length at most twice the rank bound.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Hankel

open Unshuffle

universe u

variable {F : Type u} [Field F] {α : Type} {d R : ℕ}

abbrev Omit (i : α) := {a : Option α // a ≠ some i}

def face (i : α) (w : List (Omit i)) : List (Option α) := w.map Subtype.val

structure Extension (f : List α → F) (R : ℕ) (g : List (Option α) → F) : Prop where
  rank : Realizes g R
  law : Law g
  old : ∀ t : List α, g (t.map some) = f t
  rest : ∀ (i : α) (w : List (Omit i)), g (face i w) = 0

structure Sample (f : List α → F) (R : ℕ) (g : List (Option α) → F) : Prop where
  rank : Fits g R R
  turn : ∀ (a : Option α) (t : List (Option α)), t.length < 2*R →
    g (a :: t) = -g (t ++ [a])
  drop : ∀ (v : List (Option α)) (a : Option α) (t : List (Option α)),
    v.length + t.length + 2 ≤ 2*R → g (v ++ [a,a] ++ t) = g (v ++ t)
  old : ∀ t : List α, t.length ≤ 2*R → g (t.map some) = f t
  rest : ∀ (i : α) (w : List (Omit i)), w.length ≤ 2*R → g (face i w) = 0

variable {g : List (Option α) → F} {f : List α → F}

theorem Extension.sample (e : Extension f R g) : Sample f R g :=
  ⟨e.rank.fits R, fun i t _ => e.law.turn i t, fun v i t _ => e.law.drop v i t,
    fun t _ => e.old t, fun i w _ => e.rest i w⟩

theorem Extension.vanish (e : Extension f R g) (i : α) (w : List (Option α))
    (h : some i ∉ w) : g w = 0 := by
  let z : Option α → Omit i := fun a => by
    classical
    exact if ha : a = some i then ⟨none,by simp⟩ else ⟨a,ha⟩
  have eq : face i (w.map z) = w := by
    rw [face, List.map_map, List.map_congr_left (g := id) (by
      intro a ha
      have ne : a ≠ some i := fun h' => h (h' ▸ ha)
      simp [z,ne]), List.map_id]
  exact eq ▸ e.rest i (w.map z)

theorem oldFits (e : Sample f R g) (le : d ≤ R) {r : ℕ} (a : Fits g d r) :
    Fits f d r := by
  obtain ⟨V,add,m,fd,l,row,col,h⟩ := a
  refine ⟨V,add,m,fd,l,fun u => row (u.map some),fun v => col (v.map some),?_⟩
  intro u v hu hv
  rw [h _ _ (by simpa) (by simpa), ← List.map_append, e.old _ (by simp; omega)]

theorem full [CharZero F] (hd : d ≤ R) (known : Realizes f (d+1))
    (sharp : ∀ r, Fits f d r → d + 1 ≤ r)
    (e : Sample f (R+1) g) : ∃ h, Extension f (R+1) h := by
  have lo : ∀ r, Fits g d r → d+1 ≤ r := fun r hr =>
    sharp r (oldFits e (by omega) hr)
  obtain ⟨k,dk,kr,h,rk,matchW⟩ := flat hd lo e.rank
  refine ⟨h,rk.mono (by omega), all_laws rk ?_ ?_, ?_, ?_⟩
  · intro a t ht
    rw [matchW _ (by simp; omega), matchW _ (by simp; omega), e.turn a t (by omega)]
  · intro u a t ht
    rw [matchW _ (by simp; omega), matchW _ (by simp; omega), e.drop u a t (by omega)]
  · apply (rk.pull some).eq known
    intro w hw
    rw [matchW _ (by simp; omega), e.old _ (by omega)]
  · intro i
    apply (rk.pull (Subtype.val : Omit i → Option α)).zero
    intro t ht
    rw [matchW _ (by simp; omega)]
    exact e.rest i t (by omega)

theorem criterion [CharZero F] (hd : d ≤ R) (known : Realizes f (d+1))
    (sharp : ∀ r, Fits f d r → d + 1 ≤ r) :
    (∃ h, Extension f (R+1) h) ↔ ∃ g, Sample f (R+1) g :=
  ⟨fun ⟨g,e⟩ => ⟨g,e.sample⟩, fun ⟨_,e⟩ => full hd known sharp e⟩

end BeilinsonSoule.Hankel
