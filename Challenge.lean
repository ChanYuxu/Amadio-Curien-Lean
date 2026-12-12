module
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.Data.Set.Countable

@[expose] public section
/-!
# The Amadio–Curien problem and the third stable endomorphism space
On each fixed order the bottom and all compatible meets are unique.
-/
set_option autoImplicit false
universe u v w
namespace StableBifiniteness
open Set

/-- Only meets of compatible elements are specified. -/
structure Meets (D : Type u) [PartialOrder D] where
  cap : D → D → D
  le_cap : ∀ {x a b w : D}, a ≤ w → b ≤ w → (x ≤ cap a b ↔ x ≤ a ∧ x ≤ b)
variable {D : Type u} [PartialOrder D]
namespace Meets
variable (m : Meets D) {a b w x y : D}
theorem lower (ha : a ≤ w) (hb : b ≤ w) : m.cap a b ≤ a ∧ m.cap a b ≤ b :=
  (m.le_cap ha hb).mp le_rfl
theorem l (ha : a ≤ w) (hb : b ≤ w) : m.cap a b ≤ a := (m.lower ha hb).1
theorem r (ha : a ≤ w) (hb : b ≤ w) : m.cap a b ≤ b := (m.lower ha hb).2
theorem lb (ha : a ≤ w) (hb : b ≤ w) (xa : x ≤ a) (xb : x ≤ b) :
    x ≤ m.cap a b := (m.le_cap ha hb).mpr ⟨xa,xb⟩
end Meets

/-- A nonempty directed subset, with no restriction on its cardinality. -/
structure Asc {X : Type u} [PartialOrder X] (s : Set X) : Prop where
  ne : s.Nonempty
  up : ∀ ⦃x y⦄, x ∈ s → y ∈ s → ∃ z ∈ s, x ≤ z ∧ y ≤ z
/-- A compact element lies below a member whenever it lies below the directed supremum. -/
def Compact {X : Type u} [PartialOrder X] (k : X) : Prop :=
  ∀ ⦃s : Set X⦄ ⦃x⦄, Asc s → IsLUB s x → k ≤ x → ∃ a ∈ s, k ≤ a
/-- The compact elements below x. -/
def Appr {X : Type u} [PartialOrder X] (x : X) := {a | Compact a ∧ a ≤ x}
/-- Every element is the directed supremum of the compact elements below it. -/
def Algebraic (X : Type u) [PartialOrder X] : Prop := ∀ x : X, Asc (Appr x) ∧ IsLUB (Appr x) x
/-- Algebraicity with a countable set of compact elements. -/
def Omega (X : Type u) [PartialOrder X] : Prop := Algebraic X ∧ {x : X | Compact x}.Countable
/-- A pointed dcpo where compatible meets distribute over nonempty directed suprema. -/
class Cpo (X : Type u) [PartialOrder X] where
  m : Meets X
  zero : X
  bot : ∀ x, zero ≤ x
  complete : ∀ ⦃s : Set X⦄, Asc s → ∃ x, IsLUB s x
  continuous : ∀ ⦃s : Set X⦄ ⦃x y w t : X⦄, Asc s → IsLUB s x → x ≤ w → y ≤ w →
    (∀ a ∈ s, m.cap y a ≤ t) → m.cap y x ≤ t
variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] {s : Set X}
theorem Asc.image (hs : Asc s) {f : X → Y} (hf : Monotone f) : Asc (f '' s) := by
  refine ⟨hs.ne.image f,?_⟩
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  obtain ⟨w,hw,l,r⟩ := hs.up hu hv
  exact ⟨_,⟨w,hw,rfl⟩,hf l,hf r⟩

scoped infixl:70 " ⊓ₛ " => Cpo.m.cap
/-- Scott-continuous maps preserving compatible binary meets. Strictness is optional. -/
structure Hom (X : Type u) (Y : Type v) [PartialOrder X] [PartialOrder Y]
    [Cpo X] [Cpo Y] where
  val : X → Y
  mono : Monotone val
  cont : ∀ ⦃s : Set X⦄ ⦃x y⦄, Asc s → IsLUB s x → (∀ v ∈ s, val v ≤ y) → val x ≤ y
  stable : ∀ ⦃x y w : X⦄ ⦃z : Y⦄, x ≤ w → y ≤ w →
    z ≤ val x → z ≤ val y → z ≤ val (x ⊓ₛ y)
scoped infixr:25 " ⇒ₛ " => Hom

namespace Hom
variable {X : Type u} {Y : Type v} {Z : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    [Cpo X] [Cpo Y] [Cpo Z]
instance : CoeFun (X ⇒ₛ Y) (fun _ => X → Y) := ⟨Hom.val⟩
@[ext] theorem ext {f g : X ⇒ₛ Y} (e : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext e
variable {f g h k : X ⇒ₛ Y} {x y r : X} {s : Set X}
theorem lub (f : X ⇒ₛ Y) (hs : Asc s) (hx : IsLUB s x) :
    IsLUB (f '' s) (f x) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    exact f.mono (hx.1 ha)
  intro b hb
  exact f.cont hs hx (fun a ha => hb ⟨a,ha,rfl⟩)
theorem cap (f : X ⇒ₛ Y) (hx : x ≤ r) (hy : y ≤ r) :
    f (x ⊓ₛ y) = f x ⊓ₛ f y :=
  le_antisymm (Cpo.m.lb (f.mono hx) (f.mono hy) (f.mono (Cpo.m.l hx hy))
    (f.mono (Cpo.m.r hx hy))) (f.stable hx hy
    (Cpo.m.l (f.mono hx) (f.mono hy)) (Cpo.m.r (f.mono hx) (f.mono hy)))
/-- Berry order. For x ≤ y, f(x) is the meet of f(y) and g(x). -/
def StableLE (f g : X ⇒ₛ Y) : Prop :=
  (∀ x, f x ≤ g x) ∧
  ∀ ⦃x y : X⦄ ⦃z : Y⦄, x ≤ y → z ≤ f y → z ≤ g x → z ≤ f x
/-- The partial order on maps is the stable order. -/
instance : PartialOrder (X ⇒ₛ Y) where
  le := StableLE
  le_refl _ := ⟨fun _ => le_rfl,fun _ _ _ _ _ h => h⟩
  le_trans _ _ _ a b := ⟨fun x => (a.1 x).trans (b.1 x),
    fun x y z xy zy zx => a.2 xy zy (b.2 xy (zy.trans (a.1 y)) zx)⟩
  le_antisymm _ _ h k := ext (fun x => le_antisymm (h.1 x) (k.1 x))
/-- Identity stable map. -/
def ident (X : Type u) [PartialOrder X] [Cpo X] : X ⇒ₛ X where
  val := id
  mono := monotone_id
  cont := fun _ _ _ _ l h => l.2 (fun {_} h' => h _ h')
  stable := fun _ _ _ _ hx hy => Cpo.m.lb hx hy
/-- Composition in the usual functional order. -/
def comp (f : Y ⇒ₛ Z) (g : X ⇒ₛ Y) : X ⇒ₛ Z where
  val := fun x => f (g x)
  mono := f.mono.comp g.mono
  cont := by
    intro s x y hs hx h
    apply f.cont (hs.image g.mono) (g.lub hs hx)
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv
  stable := by
    intro x y w z xw yw l r
    rw [g.cap xw yw]
    exact f.stable (g.mono xw) (g.mono yw) l r
/-- The solution builds the meet-cpo on this fixed stable order, with pointwise
directed suprema and compatible meets, and the constant bottom map as bottom. -/
noncomputable instance space : Cpo (X ⇒ₛ Y) := by sorry
end Hom

/-- Endomaps in the stable order, using compatible-meet preservation. -/
abbrev End (X : Type u) [PartialOrder X] [Cpo X] := X ⇒ₛ X
/-- All finite-image maps below the identity in the stable order. -/
def Projections (D : Type u) [PartialOrder D] [Cpo D] : Set (End D) :=
  {p | p ≤ Hom.ident D ∧ (Set.range p.val).Finite}
/-- The finite projections form a directed family with supremum the identity. -/
def StableBifinite (D : Type u) [PartialOrder D] [Cpo D] :=
  Asc (Projections D) ∧ IsLUB (Projections D) (Hom.ident D)
/-- A countably based stable bifinite. -/
def SB (D : Type u) [PartialOrder D] [Cpo D] := Omega D ∧ StableBifinite D

/-- The third iterate detects exactly the countably based stable bifinites. -/
theorem third_iff {D : Type u} [PartialOrder D] [Cpo D] :
    Omega (End (End (End D))) ↔ SB D := by sorry

/-- Each request below f(x) has a least input among those below x that meet it. -/
def LeastInputs {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] (f : X → Y) :=
  ∀ x b, b ≤ f x → ∃ a, a ≤ x ∧ b ≤ f a ∧ ∀ t, t ≤ x → b ≤ f t → a ≤ t
/-- Conditional multiplicativity, or stability by least inputs. -/
inductive Convention
  | cm
  | minimum
section
variable {X : Type u} {Y : Type v} {Z : Type w} [PartialOrder X] [PartialOrder Y]
  [PartialOrder Z] [Cpo X] [Cpo Y] [Cpo Z] {m : Convention}
/-- All stable maps in the cm case, and the maps with least inputs in the minimum case. -/
def Allowed (m : Convention) (f : X ⇒ₛ Y) := m = .minimum → LeastInputs f.val
theorem allowed_id : Allowed m (Hom.ident X) :=
  fun _ _ b h => ⟨b,h,le_rfl,fun _ _ k => k⟩
theorem Allowed.comp {f : X ⇒ₛ Y} {g : Y ⇒ₛ Z} (u : Allowed m g) (v : Allowed m f) :
    Allowed m (g.comp f) := by
  intro c x b h
  obtain ⟨t,tx,bt,least⟩ := u c (f x) b h
  obtain ⟨a,ax,ta,small⟩ := v c x t tx
  exact ⟨a,ax,bt.trans (g.mono ta),fun s sx bs => small s sx (least _ (f.mono sx) bs)⟩
end

/-- A pointed meet-cpo bundled with its order. -/
structure Obj where
  carrier : Type u
  [order : PartialOrder carrier]
  [dcpo : Cpo carrier]
attribute [instance] Obj.order Obj.dcpo
instance : CoeSort Obj.{u} (Type u) := ⟨Obj.carrier⟩
/-- Object classes in a fixed universe, ordered by inclusion. -/
abbrev ClassOf := Obj.{u} → Prop
/-- The full object class of countably based stable bifinites. -/
def StableObjects : ClassOf.{u} := fun X => SB X
section
variable {m : Convention} {C : ClassOf.{u}} {A B X : Obj.{u}}
/-- Products represent pairing for all cones in the full subcategory. -/
structure ProductOf (m : Convention) (C : ClassOf.{u}) (A B : Obj.{u}) where
  obj : Obj.{u}
  mem : C obj
  fst : obj ⇒ₛ A
  snd : obj ⇒ₛ B
  left : Allowed m fst
  right : Allowed m snd
  pair : ∀ {Z : Obj.{u}}, C Z → ∀ (f : Z ⇒ₛ A) (g : Z ⇒ₛ B), Allowed m f → Allowed m g →
    ∃! h : Z ⇒ₛ obj, Allowed m h ∧ ∀ z, fst (h z) = f z ∧ snd (h z) = g z
/-- A product choice for each pair of objects in the class. -/
structure Products (m : Convention) (C : ClassOf.{u}) where
  prod : ∀ {A B}, C A → C B → ProductOf m C A B
/-- Uncurried equality spelled out on points of the chosen products. -/
def Transposes {E Z : Obj.{u}} (P : ProductOf m C E A) (Q : ProductOf m C Z A)
    (ev : P.obj ⇒ₛ B) (f : Q.obj ⇒ₛ B) (g : Z ⇒ₛ E) :=
  ∀ v w, P.fst w = g (Q.fst v) → P.snd w = Q.snd v → ev w = f v
/-- An exponential with an evaluation map and unique transposes for all sources. -/
structure ExponentialOf (P : Products m C) (ca : C A) (cb : C B) where
  obj : Obj.{u}
  mem : C obj
  ev : (P.prod mem ca).obj ⇒ₛ B
  allowed : Allowed m ev
  universal : ∀ {Z} (cz : C Z) (f : (P.prod cz ca).obj ⇒ₛ B), Allowed m f →
    ∃! g : Z ⇒ₛ obj, Allowed m g ∧ Transposes (P.prod mem ca) (P.prod cz ca) ev f g
/-- Terminal object, binary products and exponentials in the chosen full subcategory. -/
structure CCCData (m : Convention) (C : ClassOf.{u}) where
  terminal : ∃ T, C T ∧ ∀ {Z}, C Z → ∃! f : Z ⇒ₛ T, Allowed m f
  products : Products m C
  exponentials : ∀ {A B} (ca : C A) (cb : C B), ExponentialOf products ca cb
/-- A cartesian closed full subcategory whose objects are all ω-algebraic. -/
def FullCCC (m : Convention) (C : ClassOf.{u}) : Prop := (∀ X, C X → Omega X) ∧ Nonempty (CCCData m C)
end
/-- SB is the largest cartesian closed full subcategory under either convention. -/
theorem amadio_curien (m : Convention) :
    IsGreatest {C : ClassOf.{u} | FullCCC m C} StableObjects := by sorry

open CategoryTheory
/-- An object of the full subcategory, indexed by the convention for arrows. -/
structure Member (m : Convention) (C : ClassOf.{u}) where
  space : Obj.{u}
  mem : C space
namespace Member
variable {m : Convention} {C : ClassOf.{u}} {A B Z : Member m C}
/-- All maps between these objects allowed by the convention. -/
abbrev Maps (A B : Member m C) := {f : A.space ⇒ₛ B.space // Allowed m f}
/-- The category with these arrows, identities and ordinary composition. -/
instance : Category.{u} (Member m C) where
  Hom := Maps
  id _ := ⟨Hom.ident _,allowed_id⟩
  comp f g := ⟨g.val.comp f.val,g.property.comp f.property⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
end Member
/-- Existence of a cartesian tensor with right adjoints to tensoring, on ω-algebraic objects. -/
def MathlibCCC (m : Convention) (C : ClassOf.{u}) : Prop :=
  (∀ X, C X → Omega X) ∧
    ∃ t : CartesianMonoidalCategory (Member m C),
      Nonempty (@MonoidalClosed (Member m C) _ t.toMonoidalCategory)
/-- The largest-subcategory result for any cartesian monoidal structure in Mathlib. -/
theorem amadio_curien_mathlib (m : Convention) :
    IsGreatest {C : ClassOf.{u} | MathlibCCC m C} StableObjects := by sorry

namespace OneStep
/-- A bottom, countably many points and countably many lines. -/
inductive Ladder : Type u where
  | base
  | pt : ℕ → Ladder
  | line : ℕ → Ladder
  deriving DecidableEq
open Ladder
/-- Line n contains the three points n mod 2, n + 2 and n + 3. -/
def Inc (i n : ℕ) : Prop := i = n % 2 ∨ i = n + 2 ∨ i = n + 3
/-- The incidence order with bottom, points below their lines and no further strict pairs. -/
def le : Ladder.{u} → Ladder.{u} → Prop
  | base,_ => True
  | pt i,pt j => i = j
  | pt i,line n => Inc i n
  | line m,line n => m = n
  | _,_ => False
/-- The partial order just specified. -/
instance : PartialOrder Ladder.{u} where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [le] <;> (intros; subst_vars; first | rfl | assumption)
  le_antisymm x y := by cases x <;> cases y <;> simp [le] <;> exact fun h _ => h
/-- The solution supplies bottom and compatible meets on the fixed ladder order.
Directed subsets attain their suprema here. -/
instance meetCpo : Cpo Ladder.{u} := by sorry
/-- Maps with least inputs, ordered by the inherited stable order. -/
abbrev MinimumHom (X : Type u) (Y : Type v) [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y] :=
  {f : X ⇒ₛ Y // LeastInputs f.val}
/-- The endomorphism space for the least-input convention. -/
abbrev MinimumEnd (X : Type u) [PartialOrder X] [Cpo X] := MinimumHom X X
variable {X : Type u} [PartialOrder X]
/-- Amadio and Curien, Def. 12.4.9. Take all minimal upper bounds of finite subsets of the
downward closure. The empty subset is admitted. -/
def mubDown (A : Set X) : Set X :=
  {x | ∃ F : Set X, F.Finite ∧ (∀ z ∈ F, ∃ y ∈ A, z ≤ y) ∧
    x ∈ upperBounds F ∧ ∀ y ∈ upperBounds F, y ≤ x → x ≤ y}

/-- Least set containing S and closed under the mub-down operator. -/
def miClosure (S : Set X) : Set X := {x | ∀ A : Set X, S ⊆ A → mubDown A ⊆ A → x ∈ A}
/-- Finite sets of compacts have finite closure under descent and minimal upper bounds of finite subsets. -/
def MIInfinity (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : Set X, S.Finite → (∀ x ∈ S, Compact x) → (miClosure S).Finite
/-- There is a chain of two strict steps and none of three. -/
def HeightTwo (X : Type u) [PartialOrder X] : Prop :=
  (∃ a b c : X, a < b ∧ b < c) ∧ (∀ a b c d : X, a < b → b < c → c < d → False)
/-- An injection of the power set of the naturals into the compact elements. -/
def ManyCompacts (X : Type u) [PartialOrder X] : Prop := Nonempty (Set ℕ ↪ {x : X // Compact x})

/-- The two first spaces of the ladder are order-isomorphic and ω-algebraic.
Both second spaces have at least continuum many compacts. The ladder fails (MI)∞. -/
theorem one_step :
    Countable Ladder.{u} ∧ Omega Ladder.{u} ∧ HeightTwo Ladder.{u} ∧
    (∀ x : Ladder.{u}, Compact x ∧ (Iic x).Finite) ∧
    (∀ S : Set Ladder.{u}, BddAbove S → ∃ z, IsLUB S z) ∧
    ¬ MIInfinity Ladder.{u} ∧ ¬ StableBifinite Ladder.{u} ∧
    (∀ f : End Ladder.{u}, LeastInputs f.val) ∧
    Omega (End Ladder.{u}) ∧ Omega (MinimumEnd Ladder.{u}) ∧
    ManyCompacts (End (End Ladder.{u})) ∧ ManyCompacts (MinimumEnd (End Ladder.{u})) := by sorry

end OneStep
end StableBifiniteness
