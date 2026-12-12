module

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Foundations for the Amadio–Curien problem

Order theory, stable maps, finite implication tests, the stable bifinite
class and universal properties of stable function spaces.
-/
set_option autoImplicit false

/-! ## StableBifiniteness.Order -/
section
/-!
Finite local order arguments for Sections 2–5. The set K is kept on the
ambient carrier. This avoids changing the order when a new bottom is chosen.
-/

universe u

namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D]

/-- A least upper bound inside its own ideal. -/
structure Mub (a b w : D) : Prop where
  left : a ≤ w
  right : b ≤ w
  least : ∀ ⦃x⦄, a ≤ x → b ≤ x → x ≤ w → w ≤ x

/-- Only meets of compatible elements are specified. -/
structure Meets (D : Type u) [PartialOrder D] where
  cap : D → D → D
  le_cap : ∀ {x a b w : D}, a ≤ w → b ≤ w → (x ≤ cap a b ↔ x ≤ a ∧ x ≤ b)

namespace Meets
variable (m : Meets D) {a b w x y : D}

theorem lower (ha : a ≤ w) (hb : b ≤ w) : m.cap a b ≤ a ∧ m.cap a b ≤ b :=
  (m.le_cap ha hb).mp le_rfl

theorem l (ha : a ≤ w) (hb : b ≤ w) : m.cap a b ≤ a := (m.lower ha hb).1
theorem r (ha : a ≤ w) (hb : b ≤ w) : m.cap a b ≤ b := (m.lower ha hb).2
theorem lb (ha : a ≤ w) (hb : b ≤ w) (xa : x ≤ a) (xb : x ≤ b) :
    x ≤ m.cap a b := (m.le_cap ha hb).mpr ⟨xa,xb⟩

theorem cap_left (h : a ≤ b) : m.cap a b = a :=
  le_antisymm (m.l h le_rfl) (m.lb h le_rfl le_rfl h)

theorem cap_right (h : b ≤ a) : m.cap a b = b :=
  le_antisymm (m.r le_rfl h) (m.lb le_rfl h h le_rfl)

theorem swap (ha : a ≤ w) (hb : b ≤ w) : m.cap a b = m.cap b a :=
  le_antisymm (m.lb hb ha (m.r ha hb) (m.l ha hb))
    (m.lb ha hb (m.r hb ha) (m.l hb ha))

theorem mono (ha : a ≤ w) (hb : b ≤ w) (hx : x ≤ a) (hy : y ≤ b) :
    m.cap x y ≤ m.cap a b :=
  m.lb ha hb ((m.l (hx.trans ha) (hy.trans hb)).trans hx)
    ((m.r (hx.trans ha) (hy.trans hb)).trans hy)

include m in
theorem least_mub (h : Mub a b x) (hx : x ≤ w) (hy : y ≤ w)
    (ha : a ≤ y) (hb : b ≤ y) : x ≤ y :=
  (h.least (m.lb hx hy h.left ha) (m.lb hx hy h.right hb) (m.l hx hy)).trans
    (m.r hx hy)

end Meets

/-- The consequences of M and I used on the compact elements of a meet-cpo. -/
structure Basis (D : Type u) [PartialOrder D] extends Meets D where
  K : Set D
  zero : D
  bot : ∀ x, zero ≤ x
  zero_mem : zero ∈ K
  down : ∀ {x y}, y ∈ K → x ≤ y → x ∈ K
  finite : ∀ {y}, y ∈ K → (Iic y).Finite
  join_mem : ∀ {a b w}, a ∈ K → b ∈ K → Mub a b w → w ∈ K
  alternatives : ∀ {a b}, a ∈ K → b ∈ K → {w | Mub a b w}.Finite

/-- Closure at the relative bottom c. -/
structure Closed (c : D) (B : Set D) : Prop where
  base : c ∈ B
  above : ∀ ⦃x⦄, x ∈ B → c ≤ x
  down : ∀ ⦃x y⦄, y ∈ B → c ≤ x → x ≤ y → x ∈ B
  join : ∀ ⦃a b w⦄, a ∈ B → b ∈ B → Mub a b w → w ∈ B

def Generated (c : D) (B : Set D) : Prop :=
  ∃ S : Set D, S.Finite ∧ S ⊆ B ∧ ∀ A, Closed c A → S ⊆ A → B ⊆ A

def ClosedParts (c : D) (B : Set D) : Set (Set D) :=
  {A | Closed c A ∧ A ⊆ B}

def Sparse (b : Basis D) : Prop :=
  ∀ {c B}, Closed c B → B ⊆ b.K → Generated c B → (ClosedParts c B).Finite

/-- A join-irreducible j with predecessor a in the relative interval. -/
structure Jump (c j a : D) : Prop where
  base : c ≤ a
  lt : a < j
  greatest : ∀ ⦃x⦄, c ≤ x → x < j → x ≤ a

namespace Jump

variable {c j a x y : D}

theorem above (h : Jump c j a) : c ≤ j := h.base.trans h.lt.le

theorem unique (h : Jump c j a) (g : Jump c j x) : a = x :=
  le_antisymm (g.greatest h.base h.lt) (h.greatest g.base g.lt)

theorem eq_hi (h : Jump c j a) (cl : c ≤ x) (xh : x ≤ j) (xl : ¬ x ≤ a) :
    x = j := by
  by_contra hn
  exact xl (h.greatest cl (lt_of_le_of_ne xh hn))

theorem test (h : Jump c j a) (m : Meets D) (hy : y ≤ x) (hj : j ≤ x)
    (ha : a ≤ y) (hn : ¬ j ≤ y) : m.cap y j = a := by
  have l := m.lb hy hj ha h.lt.le
  have e : m.cap y j ≠ j := fun eq => hn (eq ▸ m.l hy hj)
  exact le_antisymm (h.greatest (h.base.trans l) (lt_of_le_of_ne (m.r hy hj) e)) l

end Jump

/-- A minimal element separating a from x in an interval. -/
theorem separator (b : Basis D) {c a x w : D} (hw : w ∈ b.K)
    (hca : c ≤ a) (hax : ¬ a ≤ x) (hcx : c ≤ x) (haw : a ≤ w) (hxw : x ≤ w) :
    ∃ j, c ≤ j ∧ j ≤ a ∧ ¬ j ≤ x ∧ Jump c j (b.cap j x) := by
  let S := {j | c ≤ j ∧ j ≤ a ∧ ¬ j ≤ x}
  have hf : S.Finite := (b.finite hw).subset fun _ h => h.2.1.trans haw
  obtain ⟨j, ⟨hc,hj,hn⟩, hm⟩ := hf.exists_minimal ⟨a,hca,le_rfl,hax⟩
  have hjw := hj.trans haw
  refine ⟨j,hc,hj,hn,b.lb hjw hxw hc hcx,lt_of_le_not_ge (b.l hjw hxw)
    (fun h => hn (h.trans (b.r hjw hxw))), ?_⟩
  intro z hcz hz
  apply b.lb hjw hxw hz.le
  by_contra h
  exact hz.not_ge (hm ⟨hcz,hz.le.trans hj,h⟩ hz.le)

theorem Basis.local_join (b : Basis D) {w x y : D}
    (hw : w ∈ b.K) (hx : x ≤ w) (hy : y ≤ w) :
    ∃ m, Mub x y m ∧ m ≤ w := by
  let S := {m | m ≤ w ∧ x ≤ m ∧ y ≤ m}
  have hf : S.Finite := (b.finite hw).subset fun _ h => h.1
  obtain ⟨m, ⟨hm,hx',hy'⟩, hmin⟩ := hf.exists_minimal ⟨w,le_rfl,hx,hy⟩
  exact ⟨m,⟨hx',hy',fun _ l r h => hmin ⟨h.trans hm,l,r⟩ h⟩,hm⟩

theorem Closed.generated_of_finite_parts {B : Set D} {c : D}
    (h : Closed c B) (hf : (ClosedParts c B).Finite) : Generated c B := by
  classical
  let T := {A | A ∈ ClosedParts c B ∧ ¬ B ⊆ A}
  have ft : T.Finite := hf.subset fun _ g => g.1
  have ex : ∀ A : T, ∃ x ∈ B, x ∉ (A : Set D) := by
    intro A
    exact Set.not_subset.mp A.property.2
  choose f hf1 hf2 using ex
  let := ft.to_subtype
  refine ⟨Set.range f,Set.finite_range f, ?_, ?_⟩
  · rintro _ ⟨A,rfl⟩
    exact hf1 A
  intro A hA hg
  by_contra hn
  have hc : Closed c (A ∩ B) :=
    ⟨⟨hA.base,h.base⟩, fun _ hx => h.above hx.2,
      fun _ _ hy e g => ⟨hA.down hy.1 e g,h.down hy.2 e g⟩,
      fun _ _ _ x y m => ⟨hA.join x.1 y.1 m,h.join x.2 y.2 m⟩⟩
  let V : T := ⟨A ∩ B,⟨hc,Set.inter_subset_right⟩,fun s => hn (s.trans Set.inter_subset_left)⟩
  exact hf2 V ⟨hg ⟨V,rfl⟩,hf1 V⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Intervals -/
section
/-!
Intervals [u,p] are stored as the pair (u,p). Finite derivations use only
binary mubs, restrictions and constant intervals, including the bottom.
-/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D]

inductive Deriv (m : Meets D) (c : D) (B : Set D) (s t : D) : D → D → Prop where
  | seed : Deriv m c B s t s t
  | diag {x} : x ∈ B → Deriv m c B s t x x
  | restrict {d w a} : Deriv m c B s t d w → c ≤ a → a ≤ w →
      Deriv m c B s t (m.cap a d) a
  | join {a b d w} : c ≤ d → d ≤ w → Mub a b w →
      Deriv m c B s t (m.cap a d) a →
      Deriv m c B s t (m.cap b d) b → Deriv m c B s t d w

def ClassSet (m : Meets D) (c : D) (B : Set D) (p : D × D) : Set (D × D) :=
  {q | Deriv m c B p.1 p.2 q.1 q.2}

def Roles (c : D) (B : Set D) : Set (D × D) :=
  {p | p.2 ∈ B ∧ Jump c p.2 p.1}

def Colors (m : Meets D) (c : D) (B : Set D) : Set (Set (D × D)) :=
  ClassSet m c B '' Roles c B

def FewColors (b : Basis D) : Prop :=
  ∀ {c B}, Closed c B → B ⊆ b.K → Generated c B → (Colors b.toMeets c B).Finite

variable {b : Basis D} {m : Meets D} {c d x y z s t a u v w : D}
    {B A : Set D} {p q : D × D}

theorem Deriv.valid (h : Deriv m c B s t u v) (cl : Closed c B)
    (ht : t ∈ B) (cs : c ≤ s) (st : s ≤ t) :
    v ∈ B ∧ c ≤ u ∧ u ≤ v := by
  induction h with
  | seed => exact ⟨ht,cs,st⟩
  | diag hx => exact ⟨hx,cl.above hx,le_rfl⟩
  | restrict _ ca aw ih =>
    exact ⟨cl.down ih.1 ca aw, m.lb aw ih.2.2 ca ih.2.1, m.l aw ih.2.2⟩
  | join cd dw j _ _ l r => exact ⟨cl.join l.1 r.1 j,cd,dw⟩

theorem Deriv.subst (h : Deriv m d A x y u v) (cd : c ≤ d) (ab : A ⊆ B)
    (e : Deriv m c B s t x y) : Deriv m c B s t u v := by
  induction h with
  | seed => exact e
  | diag hx => exact .diag (ab hx)
  | restrict _ da aw ih => exact .restrict ih (cd.trans da) aw
  | join dd dw j _ _ l r => exact .join (cd.trans dd) dw j l r

theorem cls_le : ClassSet m c B q ⊆ ClassSet m c B p ↔
    Deriv m c B p.1 p.2 q.1 q.2 := by
  constructor
  · exact fun h => h (show q ∈ ClassSet m c B q from .seed)
  · intro e r hr
    exact Deriv.subst hr le_rfl (Set.Subset.refl _) e

theorem cls_to_old (cd : c ≤ d) (ab : A ⊆ B)
    (e : ClassSet m d A q ⊆ ClassSet m d A p) :
    ClassSet m c B q ⊆ ClassSet m c B p :=
  cls_le.mpr ((cls_le.mp e).subst cd ab .seed)

theorem cls_eq_of_subinterval (h : Jump d v u) (hv : v ∈ B)
    (cl : Closed c B) (cd : c ≤ d)
    (cx : c ≤ x) (xv : x ≤ v) (nx : ¬ x ≤ u) :
    ClassSet m c B (m.cap x u,x) = ClassSet m c B (u,v) := by
  have hcu := cd.trans h.base
  apply Set.Subset.antisymm
  · exact cls_le.mpr (.restrict .seed cx xv)
  · apply cls_le.mpr
    have hm : Mub x u v := by
      refine ⟨xv,h.lt.le,?_⟩
      intro y xy uy yv
      exact (h.eq_hi (h.base.trans uy) yv (fun e => nx (xy.trans e))).ge
    have hd : Deriv m c B (m.cap x u) x (m.cap u u) u := by
      rw [m.cap_left le_rfl]
      exact .diag (cl.down hv hcu h.lt.le)
    exact .join hcu h.lt.le hm .seed hd

/-- The original class of a relative jump can be computed on its interval
itself. A minimal crossing element gives a restriction with exactly this class. -/
theorem older (cl : Closed c B) (sub : B ⊆ b.K) (cd : c ≤ d) (ab : A ⊆ B)
    (h : p ∈ Roles d A) :
    ∃ q ∈ Roles c B, q.2 ≤ p.2 ∧ ¬ q.2 ≤ d ∧
        ClassSet b.toMeets c B q = ClassSet b.toMeets c B p := by
  have hpb := ab h.1
  have hj : Jump d p.2 p.1 := h.2
  obtain ⟨j,cj,jp,jn,hj'⟩ := separator b (sub hpb) (cd.trans hj.above)
    hj.lt.not_ge (cd.trans hj.base) le_rfl hj.lt.le
  exact ⟨(b.cap j p.1,j), ⟨cl.down hpb cj jp,hj'⟩, jp,
    fun jd => jn (jd.trans hj.base),
    cls_eq_of_subinterval hj hpb cl cd cj jp jn⟩

theorem older_fixed {c₀ : D} {B₀ : Set D}
    (cl : Closed c B) (sub : B ⊆ b.K) (cd : c ≤ d) (ab : A ⊆ B)
    (oc : c₀ ≤ c) (ob : B ⊆ B₀) (h : p ∈ Roles d A) :
    ∃ q ∈ Roles c B, q.2 ≤ p.2 ∧ ¬ q.2 ≤ d ∧
        ClassSet b.toMeets c₀ B₀ q = ClassSet b.toMeets c₀ B₀ p := by
  obtain ⟨q,qb,hq,hn,he⟩ := older cl sub cd ab h
  exact ⟨q,qb,hq,hn,Set.Subset.antisymm (cls_to_old oc ob he.subset)
    (cls_to_old oc ob he.symm.subset)⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Diagram -/
section
/-!
Finite labelled trees built by disjoint union and one connecting edge.
Assignments are indexed by the actual vertices. A background restricts
the values available in sections, without changing the underlying tree.
-/

universe u

namespace StableBifiniteness
open Set

structure Diagram (D : Type u) where
  V : Type
  fin : Finite V
  w : V → D
  sat : (V → D) → Prop

attribute [instance] Diagram.fin

variable {D : Type u} [PartialOrder D]

def single (w : D) : Diagram D where
  V := Unit
  fin := inferInstance
  w := fun _ => w
  sat := fun f => f () ≤ w

def glue (m : Meets D) (P Q : Diagram D) (i : P.V) (j : Q.V) (e : D) : Diagram D where
  V := P.V ⊕ Q.V
  fin := by let := Fintype.ofFinite P.V; let := Fintype.ofFinite Q.V; infer_instance
  w := Sum.elim P.w Q.w
  sat := fun z =>
    P.sat (fun k => z (.inl k)) ∧ Q.sat (fun k => z (.inr k)) ∧
      m.cap (z (.inl i)) e = m.cap (z (.inr j)) e

inductive Tree (m : Meets D) (c : D) (B : Set D) : Diagram D → Prop where
  | pt {x} : x ∈ B → Tree m c B (single x)
  | link {P Q} : Tree m c B P → Tree m c B Q →
      ∀ {i : P.V} {j : Q.V} {e : D}, c ≤ e → e ≤ P.w i → e ≤ Q.w j →
      Tree m c B (glue m P Q i j e)

def LowBound (P : Diagram D) (c : D) (g : P.V → D) : Prop :=
  P.sat g ∧ ∀ i, c ≤ g i

def Tag (m : Meets D) (P : Diagram D) (g : P.V → D) (i : P.V) (p : D × D) : Prop :=
  p.2 ≤ P.w i ∧ m.cap p.2 (g i) = p.1

def Forces (P : Diagram D) (g : P.V → D) (i : P.V) (p : D) (j : P.V) (q : D) : Prop :=
  ∀ z, P.sat z → g ≤ z → p ≤ z i → q ≤ z j

def TwoInput (P : Diagram D) (g : P.V → D) (i : P.V) (p : D)
    (j : P.V) (q : D) (k : P.V) (r : D) : Prop :=
  (∀ z, P.sat z → g ≤ z → p ≤ z i → q ≤ z j → r ≤ z k) ∧
    ¬ Forces P g i p k r ∧ ¬ Forces P g j q k r

variable {m : Meets D} {b : Basis D} {B A : Set D} {c d e : D}
    {P Q : Diagram D} {g z : P.V → D}

theorem Tree.weaken (t : Tree m c B P) (dc : d ≤ c) (ba : B ⊆ A) :
    Tree m d A P := by
  induction t with
  | pt hx => exact .pt (ba hx)
  | link _ _ ce l r ih ih' => exact .link ih ih' (dc.trans ce) l r

theorem Tree.label (t : Tree m c B P) (i : P.V) : P.w i ∈ B := by
  induction t with
  | pt hx => exact hx
  | link _ _ _ _ _ ih ih' =>
    cases i with
    | inl i => exact ih i
    | inr j => exact ih' j

theorem Tree.top (t : Tree m c B P) : P.sat P.w := by
  induction t with
  | pt => exact le_rfl
  | link _ _ _ l r ih ih' =>
    exact ⟨ih,ih',(m.cap_right l).trans (m.cap_right r).symm⟩

theorem Tree.bound (t : Tree m c B P) (hz : P.sat z) : z ≤ P.w := by
  induction t with
  | pt => intro i; cases i; exact hz
  | @link X Y _ _ i j e _ _ _ ih ih' =>
    change X.sat (fun k => z (.inl k)) ∧ Y.sat (fun k => z (.inr k)) ∧ _ at hz
    rintro (k|k)
    · exact ih hz.1 k
    · exact ih' hz.2.1 k

theorem Tree.finite (t : Tree b.toMeets c B P) (sub : B ⊆ b.K) :
    {z | P.sat z}.Finite := by
  have f : ∀ i, (Iic (P.w i)).Finite := fun i => b.finite (sub (t.label i))
  exact (Set.Finite.pi' f).subset (fun _ hz i => t.bound hz i)

theorem Meets.nested (m : Meets D) {x y z w : D}
    (hx : x ≤ w) (hy : y ≤ w) (hz : z ≤ w) :
    m.cap (m.cap x y) z = m.cap (m.cap x z) (m.cap y z) := by
  have hxy := (m.l hx hy).trans hx
  have hxz := (m.l hx hz).trans hx
  have hyz := (m.l hy hz).trans hy
  apply le_antisymm
  · have l := m.l hxy hz
    have r := m.r hxy hz
    exact m.lb hxz hyz (m.lb hx hz (l.trans (m.l hx hy)) r)
      (m.lb hy hz (l.trans (m.r hx hy)) r)
  · have l := m.l hxz hyz
    have r := m.r hxz hyz
    exact m.lb hxy hz (m.lb hx hy (l.trans (m.l hx hz)) (r.trans (m.l hy hz)))
      (r.trans (m.r hy hz))

theorem Tree.cap (t : Tree m c B P) (hg : P.sat g) (hz : P.sat z) :
    P.sat (fun i => m.cap (g i) (z i)) := by
  induction t with
  | pt hx => exact (m.l hg hz).trans hg
  | @link X Y tx ty i j e _ l r ih ih' =>
    change X.sat (fun k => g (.inl k)) ∧ Y.sat (fun k => g (.inr k)) ∧
      m.cap (g (.inl i)) e = m.cap (g (.inr j)) e at hg
    change X.sat (fun k => z (.inl k)) ∧ Y.sat (fun k => z (.inr k)) ∧
      m.cap (z (.inl i)) e = m.cap (z (.inr j)) e at hz
    refine ⟨ih hg.1 hz.1, ih' hg.2.1 hz.2.1, ?_⟩
    change m.cap (m.cap (g (.inl i)) (z (.inl i))) e =
      m.cap (m.cap (g (.inr j)) (z (.inr j))) e
    rw [m.nested (tx.bound hg.1 i) (tx.bound hz.1 i) l,
      m.nested (ty.bound hg.2.1 j) (ty.bound hz.2.1 j) r, hg.2.2,hz.2.2]

theorem Tree.inter (t : Tree m c B P)
    (hg : LowBound P c g) (hz : LowBound P c z) :
    LowBound P c (fun i => m.cap (g i) (z i)) :=
  ⟨t.cap hg.1 hz.1,fun i => m.lb (t.bound hg.1 i) (t.bound hz.1 i) (hg.2 i) (hz.2 i)⟩

theorem low_glue {a : Q.V → D} {i : P.V} {j : Q.V}
    (hg : LowBound P c g) (ha : LowBound Q c a) (he : m.cap (g i) e = m.cap (a j) e) :
    LowBound (glue m P Q i j e) c (Sum.elim g a) := by
  refine ⟨⟨hg.1,ha.1,he⟩,?_⟩
  rintro (k|k)
  · exact hg.2 k
  · exact ha.2 k

theorem Forces.failure {i j : P.V} {p q : D} (h : ¬ Forces P g i p j q) :
    ∃ z, P.sat z ∧ g ≤ z ∧ p ≤ z i ∧ ¬ q ≤ z j := by
  classical
  by_contra hn
  exact h (fun z hz gz pz => Classical.byContradiction fun nq => hn ⟨z,hz,gz,pz,nq⟩)

end StableBifiniteness

end

/-! ## StableBifiniteness.Reach -/
section
/-!
An implication implies inclusion of interval classes (Lemma 4.1).
At each vertex take the largest derivable upper entry. The edge equations
follow by restriction and this local maximality.
-/

universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] {b : Basis D} {m : Meets D}
  {c a d e x y z w : D} {B A : Set D} {p q : D × D}

theorem Meets.cut (m : Meets D) (xe : x ≤ e) (ew : e ≤ w) (yw : y ≤ w) :
    m.cap x (m.cap y e) = m.cap x y := by
  have xw := xe.trans ew
  have yw' := (m.l yw ew).trans yw
  apply le_antisymm
  · exact m.lb xw yw (m.l xw yw') ((m.r xw yw').trans (m.l yw ew))
  · have l := m.l xw yw
    exact m.lb xw yw' l (m.lb yw ew (m.r xw yw) (l.trans xe))

theorem Meets.cut' (m : Meets D) (xe : x ≤ e) (ew : e ≤ w) (yw : y ≤ w) :
    m.cap x (m.cap e y) = m.cap x y := by
  rw [m.swap ew yw,m.cut xe ew yw]

def Attain (m : Meets D) (c : D) (B : Set D) (p : D × D) (g w : D) :=
  {v : D | c ≤ v ∧ v ≤ w ∧ Deriv m c B p.1 p.2 (m.cap v g) v}

theorem greatest_attain (sub : B ⊆ b.K) (hw : w ∈ B)
    (ha : a ∈ B) (ca : c ≤ a) (aw : a ≤ w) (p : D × D) :
    ∃ z, IsGreatest (Attain b.toMeets c B p a w) z := by
  have h : a ∈ Attain b.toMeets c B p a w :=
    ⟨ca,aw, by rw [b.cap_left le_rfl]; exact .diag ha⟩
  have hf : (Attain b.toMeets c B p a w).Finite :=
    (b.finite (sub hw)).subset (fun _ g => g.2.1)
  obtain ⟨z,az,hz,mx⟩ := hf.exists_le_maximal h
  refine ⟨z,hz,?_⟩
  intro y hy
  obtain ⟨v,mv,vw⟩ := b.local_join (sub hw) hz.2.1 hy.2.1
  have av := az.trans mv.left
  have hv : v ∈ Attain b.toMeets c B p a w :=
    ⟨ca.trans av,vw,by rw [b.cap_right av]; exact .join ca av mv hz.2.2 hy.2.2⟩
  exact mv.right.trans (mx hv mv.left)

theorem cross_edge (h : IsGreatest (Attain m c A p x a) y)
    {a' x' y' : D} (h' : IsGreatest (Attain m c A p x' a') y')
    (ea : e ≤ a) (ea' : e ≤ a') (xa : x ≤ a) (xa' : x' ≤ a') (ce : c ≤ e)
    (eq : m.cap x e = m.cap x' e) : m.cap y e ≤ m.cap y' e := by
  have ya := h.1.2.1
  have y'a' := h'.1.2.1
  have le := m.r ya ea
  have ly := m.l ya ea
  have low := m.lb ya ea h.1.1 ce
  apply m.lb y'a' ea' _ le
  apply h'.2
  refine ⟨low,le.trans ea',?_⟩
  have rest := Deriv.restrict h.1.2.2 low ly
  rw [m.cut' ly ya xa, ← m.cut le ea xa, eq, m.cut le ea' xa'] at rest
  exact rest

variable {X : Diagram D} {g f : X.V → D}

theorem Tree.realize (t : Tree m c B X) (hg : X.sat g)
    (hf : ∀ i, IsGreatest (Attain m c A p (g i) (X.w i)) (f i)) : X.sat f := by
  induction t with
  | pt => exact (hf ()).1.2.1
  | @link X Y tx ty i j e ce l r ih ih' =>
    change X.sat (fun k => g (.inl k)) ∧ Y.sat (fun k => g (.inr k)) ∧
      m.cap (g (.inl i)) e = m.cap (g (.inr j)) e at hg
    have hl : ∀ k, IsGreatest (Attain m c A p (g (.inl k)) (X.w k)) (f (.inl k)) :=
      fun k => hf (.inl k)
    have hr : ∀ k, IsGreatest (Attain m c A p (g (.inr k)) (Y.w k)) (f (.inr k)) :=
      fun k => hf (.inr k)
    have gx := tx.bound hg.1 i
    have gy := ty.bound hg.2.1 j
    exact ⟨ih hg.1 hl,ih' hg.2.1 hr,le_antisymm
      (cross_edge (hl i) (hr j) l r gx gy ce hg.2.2)
      (cross_edge (hr j) (hl i) r l gy gx ce hg.2.2.symm)⟩

theorem force_deriv (cl : Closed c B) (sub : B ⊆ b.K) (t : Tree b.toMeets c B X)
    (hg : LowBound X c g) {i j : X.V}
    (hp : Tag b.toMeets X g i p) (hq : Tag b.toMeets X g j q)
    (cp : c ≤ p.2) (cq : c ≤ q.2) (h : Forces X g i p.2 j q.2) :
    ClassSet b.toMeets c B q ⊆ ClassSet b.toMeets c B p := by
  have gw := t.bound hg.1
  have mem : ∀ u, g u ∈ B := fun u => cl.down (t.label u) (hg.2 u) (gw u)
  choose f hf using fun u => greatest_attain sub (t.label u) (mem u) (hg.2 u) (gw u) p
  have sf : X.sat f := t.realize hg.1 hf
  have gf : g ≤ f := by
    intro u
    apply (hf u).2
    exact ⟨hg.2 u,gw u,by rw [b.cap_left le_rfl]; exact .diag (mem u)⟩
  have pi : p.2 ≤ f i := by
    apply (hf i).2
    exact ⟨cp,hp.1,by rw [hp.2]; exact .seed⟩
  have qj := h f sf gf pi
  have hq' := Deriv.restrict (hf j).1.2.2 cq qj
  rw [b.cut' qj (t.bound sf j) (gw j),hq.2] at hq'
  exact cls_le.mpr hq'

end StableBifiniteness

end

/-! ## StableBifiniteness.Unroll -/
section
/-! Unfold interval derivations, retaining a witness for each failed output. -/

universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] {b : Basis D} {m : Meets D}
    {c a d e u v w : D} {B : Set D} {p q : D × D}

def ProofTree (m : Meets D) (c : D) (B : Set D) (p : D × D) (u v : D) : Prop :=
  ∃ (X : Diagram D) (_ : Tree m c B X) (g : X.V → D) (_ : LowBound X c g) (i : X.V),
    X.w i = v ∧ g i = u ∧
    ∀ z, X.sat z → g ≤ z → ¬ v ≤ z i →
      ∃ k : X.V, X.w k = p.2 ∧ g k = p.1 ∧ ¬ p.2 ≤ z k

theorem ProofTree.cut (cl : Closed c B)
    (h : ProofTree m c B p d w) (ca : c ≤ a) (aw : a ≤ w) :
    ProofTree m c B p (m.cap a d) a := by
  obtain ⟨X,t,g,hg,i,wi,gi,hf⟩ := h
  have ax : a ≤ X.w i := aw.trans wi.ge
  have da := t.bound hg.1 i
  have cg := m.lb ax da ca (hg.2 i)
  let T := single a
  have tt : Tree m c B T := .pt (cl.down (t.label i) ca ax)
  let f : T.V → D := fun _ => m.cap a (g i)
  have hh : LowBound T c f := ⟨m.l ax da,fun _ => cg⟩
  have eq : m.cap (g i) a = m.cap (f ()) a :=
    (m.swap da ax).trans (m.cap_left (m.l ax da)).symm
  refine ⟨glue m X T i () a, .link t tt ca ax le_rfl,
    Sum.elim g f, low_glue hg hh eq,.inr (),rfl, ?_, ?_⟩
  · change m.cap a (g i) = m.cap a d
    rw [gi]
  intro z hz gz hn
  have hn' : ¬ w ≤ z (.inl i) := by
    intro h
    have zz : m.cap (z (.inl i)) a = m.cap (z (.inr ())) a := hz.2.2
    rw [m.cap_right (aw.trans h)] at zz
    exact hn (zz.le.trans (m.l (show z (.inr ()) ≤ a from hz.2.1) le_rfl))
  obtain ⟨k,hk,gk,nk⟩ := hf (fun j => z (.inl j)) hz.1 (fun j => gz (.inl j)) hn'
  exact ⟨.inl k,hk,gk,nk⟩

theorem ProofTree.merge (cl : Closed c B) (cd : c ≤ d) (dw : d ≤ w)
    (mu : Mub a e w) (h : ProofTree m c B p (m.cap a d) a)
    (h' : ProofTree m c B p (m.cap e d) e) : ProofTree m c B p d w := by
  obtain ⟨X,tx,g,hg,i,wi,gi,hf⟩ := h
  obtain ⟨Y,ty,k,hk,j,wj,kj,hf'⟩ := h'
  have ax : a ≤ X.w i := wi.ge
  have ey : e ≤ Y.w j := wj.ge
  have ca : c ≤ a := wi ▸ cl.above (tx.label i)
  have ce : c ≤ e := wj ▸ cl.above (ty.label j)
  have wb := cl.join (show a ∈ B from wi ▸ tx.label i)
    (show e ∈ B from wj ▸ ty.label j) mu
  let V := single w
  have tv : Tree m c B V := .pt wb
  let l : V.V → D := fun _ => d
  have hl : LowBound V c l := ⟨dw,fun _ => cd⟩
  let Z := glue m V X () i a
  have tz : Tree m c B Z := .link tv tx ca mu.left ax
  have eq : m.cap d a = m.cap (g i) a := by
    rw [gi,m.cap_left (m.l mu.left dw),m.swap dw mu.left]
  have eq' : m.cap d e = m.cap (k j) e := by
    rw [kj,m.cap_left (m.l mu.right dw),m.swap dw mu.right]
  have hgl : LowBound Z c (Sum.elim l g) := low_glue hl hg eq
  refine ⟨glue m Z Y (.inl ()) j e, .link tz ty ce mu.right ey,
    Sum.elim (Sum.elim l g) k,low_glue hgl hk eq',.inl (.inl ()),rfl,rfl,?_⟩
  intro z hz gz hn
  have zw : z (.inl (.inl ())) ≤ w := hz.1.1
  by_cases ai : a ≤ z (.inl (.inr i))
  · have he : ¬ e ≤ z (.inr j) := by
      intro ej
      have l1 : m.cap (z (.inl (.inl ()))) a = m.cap (z (.inl (.inr i))) a := hz.1.2.2
      have l2 : m.cap (z (.inl (.inl ()))) e = m.cap (z (.inr j)) e := hz.2.2
      rw [m.cap_right ai] at l1
      rw [m.cap_right ej] at l2
      exact hn (mu.least (l1.ge.trans (m.l zw mu.left)) (l2.ge.trans (m.l zw mu.right)) zw)
    obtain ⟨r,wr,kr,nr⟩ := hf' (fun q => z (.inr q)) hz.2.1 (fun q => gz (.inr q)) he
    exact ⟨.inr r,wr,kr,nr⟩
  · obtain ⟨r,wr,gr,nr⟩ := hf (fun q => z (.inl (.inr q))) hz.1.2.1
      (fun q => gz (.inl (.inr q))) ai
    exact ⟨.inl (.inr r),wr,gr,nr⟩

theorem Deriv.unroll (cl : Closed c B) (hp : p ∈ Roles c B)
    (h : Deriv m c B p.1 p.2 u v) : ProofTree m c B p u v := by
  induction h with
  | seed =>
    refine ⟨single p.2,.pt hp.1,fun _ => p.1,⟨hp.2.lt.le,fun _ => hp.2.base⟩,
      (),rfl,rfl,?_⟩
    exact fun _ _ _ hn => ⟨(),rfl,rfl,hn⟩
  | @diag x hx =>
    refine ⟨single x,.pt hx,fun _ => x,⟨le_rfl,fun _ => cl.above hx⟩,(),rfl,rfl,?_⟩
    exact fun _ _ hz hn => (hn (hz ())).elim
  | restrict _ ca aw ih => exact ih.cut cl ca aw
  | join cd dw mu _ _ l r => exact l.merge cl cd dw mu r

/-- A single input and output are full vertices, with exactly the displayed
background values. The vertices may coincide in a reflexive implication. -/
def Flow (m : Meets D) (c : D) (B : Set D) (p q : D × D) : Prop :=
  ∃ (X : Diagram D) (_ : Tree m c B X) (g : X.V → D) (_ : LowBound X c g) (i j : X.V),
    X.w i = p.2 ∧ g i = p.1 ∧ X.w j = q.2 ∧ g j = q.1 ∧ Forces X g i p.2 j q.2

theorem flow_of_class (cl : Closed c B) (sub : B ⊆ b.K)
    (hp : p ∈ Roles c B) (hq : q ∈ Roles c B)
    (e : ClassSet b.toMeets c B q ⊆ ClassSet b.toMeets c B p) :
    Flow b.toMeets c B p q := by
  obtain ⟨X,t,g,hg,j,wj,gj,hf⟩ := (cls_le.mp e).unroll cl hp
  let S := {z | X.sat z ∧ ¬ q.2 ≤ z j}
  have fs : S.Finite := (t.finite sub).subset fun _ h => h.1
  have gm : g ∈ S := ⟨hg.1,fun e' => hq.2.lt.not_ge (e'.trans gj.le)⟩
  obtain ⟨z,gz,⟨hz,hn⟩,mx⟩ := fs.exists_le_maximal gm
  obtain ⟨i,wi,gi,ni⟩ := hf z hz gz hn
  have zi := le_antisymm (hp.2.greatest ((hg.2 i).trans (gz i))
    (lt_of_le_not_ge ((t.bound hz i).trans wi.le) ni)) (gi.ge.trans (gz i))
  have zj := le_antisymm (hq.2.greatest ((hg.2 j).trans (gz j))
    (lt_of_le_not_ge ((t.bound hz j).trans wj.le) hn)) (gj.ge.trans (gz j))
  refine ⟨X,t,z,⟨hz,fun r => (hg.2 r).trans (gz r)⟩,i,j,wi,zi,wj,zj,?_⟩
  intro y hy zy yi
  by_contra ny
  exact ni (yi.trans (mx ⟨hy,ny⟩ zy i))

end StableBifiniteness

end

/-! ## StableBifiniteness.Propagation -/
section
/-!
Propagation along a tree. A value below the propagated value at a vertex
can be read at either end of the path in every section. This gives the
symmetry needed for the doubled composite without enumerating its path.
-/
universe u
namespace StableBifiniteness
variable {D : Type u} [PartialOrder D] {m : Meets D} {c x e : D}
    {B : Set D} {X Y : Diagram D} {i : X.V} {j : Y.V}
    {f g : X.V → D} {h : Y.V → D}

structure Spread (X : Diagram D) (i : X.V) (x : D) (f : X.V → D) : Prop where
  sat : X.sat f
  at_root : f i = x
  along : ∀ k d, d ≤ f k → ∀ s, X.sat s → (d ≤ s i ↔ d ≤ s k)

theorem Spread.le (sf : Spread X i x f) (k : X.V) : f k ≤ x := by
  rw [← sf.at_root]
  exact (sf.along k _ le_rfl f sf.sat).mpr le_rfl

theorem Spread.least (sf : Spread X i x f) (hg : X.sat g) (gx : x ≤ g i) :
    f ≤ g :=
  fun k => (sf.along k _ le_rfl g hg).mp ((sf.le k).trans gx)

theorem Spread.reflect (sf : Spread X i x f) (hg : X.sat g) (gf : g ≤ f)
    {z : X.V → D} (hz : X.sat z) (gz : g i ≤ z i) : g ≤ z :=
  fun k => (sf.along k _ (gf k) z hz).mp
    (((sf.along k _ (gf k) g hg).mpr le_rfl).trans gz)

theorem Tree.across (tx : Tree m c B X) (ty : Tree m c B Y)
    {a : X.V} {b : Y.V} (l : e ≤ X.w a) (r : e ≤ Y.w b)
    {s : (X.V ⊕ Y.V) → D} (hs : (glue m X Y a b e).sat s)
    {d : D} (de : d ≤ e) : d ≤ s (.inl a) ↔ d ≤ s (.inr b) := by
  have lx := tx.bound (show X.sat (fun k => s (.inl k)) from hs.1) a
  have ry := ty.bound (show Y.sat (fun k => s (.inr k)) from hs.2.1) b
  have eq : m.cap (s (.inl a)) e = m.cap (s (.inr b)) e := hs.2.2
  exact ⟨fun h => (m.lb lx l h de).trans (eq.le.trans (m.l ry r)),
         fun h => (m.lb ry r h de).trans (eq.ge.trans (m.l lx l))⟩

theorem Tree.spread (t : Tree m c B X) (i : X.V) (cx : c ≤ x) (xw : x ≤ X.w i) :
    ∃ f, Spread X i x f ∧ ∀ k, c ≤ f k := by
  induction t generalizing x with
  | pt =>
    refine ⟨fun _ => x,⟨xw,rfl,?_⟩,fun _ => cx⟩
    intro k d _ s _
    cases k; cases i; rfl
  | @link P Q tp tq a b e ce l r ih ih' =>
    cases i with
    | inl i =>
      obtain ⟨g,hg,bg⟩ := ih i cx xw
      have ga := tp.bound hg.sat a
      have cq := m.lb ga l (bg a) ce
      obtain ⟨h,hh,bh⟩ := ih' b cq ((m.r ga l).trans r)
      have eq : m.cap (g a) e = m.cap (h b) e := by
        rw [hh.at_root,m.cap_left (m.r ga l)]
      have sf := low_glue (i := a) (j := b) (show LowBound P c g from ⟨hg.sat,bg⟩)
        (show LowBound Q c h from ⟨hh.sat,bh⟩) eq
      refine ⟨Sum.elim g h,⟨sf.1,hg.at_root,?_⟩,sf.2⟩
      rintro (k|k) d hd s hs
      · exact hg.along k d hd (fun u => s (.inl u)) hs.1
      · have dz : d ≤ m.cap (g a) e := le_trans hd (hh.le k)
        exact (hg.along a d (dz.trans (m.l ga l)) (fun u => s (.inl u)) hs.1).trans
          ((tp.across tq l r hs (dz.trans (m.r ga l))).trans
            (hh.along k d hd (fun u => s (.inr u)) hs.2.1))
    | inr i =>
      obtain ⟨h,hh,bh⟩ := ih' i cx xw
      have hb := tq.bound hh.sat b
      have cp := m.lb hb r (bh b) ce
      obtain ⟨g,hg,bg⟩ := ih a cp ((m.r hb r).trans l)
      have eq : m.cap (g a) e = m.cap (h b) e := by
        rw [hg.at_root,m.cap_left (m.r hb r)]
      have sf := low_glue (i := a) (j := b) (show LowBound P c g from ⟨hg.sat,bg⟩)
        (show LowBound Q c h from ⟨hh.sat,bh⟩) eq
      refine ⟨Sum.elim g h,⟨sf.1,hh.at_root,?_⟩,sf.2⟩
      rintro (k|k) d hd s hs
      · have dz : d ≤ m.cap (h b) e := le_trans hd (hg.le k)
        exact (hh.along b d (dz.trans (m.l hb r)) (fun u => s (.inr u)) hs.2.1).trans
          ((tp.across tq l r hs (dz.trans (m.r hb r))).symm.trans
            (hg.along k d hd (fun u => s (.inl u)) hs.1))
      · exact hh.along k d hd (fun u => s (.inr u)) hs.2.1

/-- Countersection for the two consecutive copies of a channel with a cut.
The countersection has to lie above the relative bottom but is not required
to lie above the background of the implication. -/
theorem repeat_counter (t : Tree m c B X) {a z : X.V} {p u : D}
    (wa : X.w a = p) (wz : X.w z = p) (hj : Jump c p u)
    (cut : ∃ v, LowBound X c v ∧ p ≤ v a ∧ ¬ p ≤ v z) :
    ∃ r, LowBound (glue m X X z a p) c r ∧
      p ≤ r (.inl a) ∧ r (.inr z) = u := by
  obtain ⟨v,hv,va,vz⟩ := cut
  obtain ⟨f,hf,bf⟩ := t.spread a hj.above wa.ge
  obtain ⟨g,hg,bg⟩ := t.spread z hj.base (hj.lt.le.trans wz.ge)
  have zl : f z ≤ u :=
    hj.greatest (bf z) (lt_of_le_not_ge (hf.le z)
      (fun hz => vz (hz.trans (hf.least hv.1 va z))))
  have l : f z ≤ g a := (hf.along z _ le_rfl g hg.sat).mpr (zl.trans hg.at_root.ge)
  have r : g a ≤ f z := (hg.along a _ le_rfl f hf.sat).mpr
    ((hg.le a).trans (hj.lt.le.trans hf.at_root.ge))
  have eq : m.cap (f z) p = m.cap (g a) p := congrArg (fun d => m.cap d p) (le_antisymm l r)
  exact ⟨Sum.elim f g,low_glue ⟨hf.sat,bf⟩ ⟨hg.sat,bg⟩ eq,hf.at_root.ge,hg.at_root⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Domain -/
section
/-!
Pointed meet dcpos and compact elements. The total operation in Meets
is used only with a supplied common upper bound. The meet continuity
field states the upper-bound part of the directed least-upper-bound law.
The lower-bound part follows from monotonicity.
-/
universe u v w
namespace StableBifiniteness
open Set

structure Asc {X : Type u} [PartialOrder X] (s : Set X) : Prop where
  ne : s.Nonempty
  up : ∀ ⦃x y⦄, x ∈ s → y ∈ s → ∃ z ∈ s, x ≤ z ∧ y ≤ z

def Compact {X : Type u} [PartialOrder X] (k : X) : Prop :=
  ∀ ⦃s : Set X⦄ ⦃x⦄, Asc s → IsLUB s x → k ≤ x → ∃ a ∈ s, k ≤ a

def Appr {X : Type u} [PartialOrder X] (x : X) := {a | Compact a ∧ a ≤ x}

def Algebraic (X : Type u) [PartialOrder X] : Prop :=
  ∀ x : X, Asc (Appr x) ∧ IsLUB (Appr x) x

def Finitary (X : Type u) [PartialOrder X] : Prop :=
  ∀ a : X, Compact a → (Iic a).Finite

def Compatible {X : Type u} [PartialOrder X] (x y : X) : Prop :=
  ∃ z, x ≤ z ∧ y ≤ z

class Cpo (X : Type u) [PartialOrder X] where
  m : Meets X
  zero : X
  bot : ∀ x, zero ≤ x
  complete : ∀ ⦃s : Set X⦄, Asc s → ∃ x, IsLUB s x
  continuous : ∀ ⦃s : Set X⦄ ⦃x y w t : X⦄, Asc s → IsLUB s x → x ≤ w → y ≤ w →
    (∀ a ∈ s, m.cap y a ≤ t) → m.cap y x ≤ t

variable {X : Type u} {Y : Type v} {Z : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    {s : Set X} {a x k y z d : X}

theorem Asc.image (hs : Asc s) {f : X → Y} (hf : Monotone f) : Asc (f '' s) := by
  refine ⟨hs.ne.image f,?_⟩
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  obtain ⟨w,hw,l,r⟩ := hs.up hu hv
  exact ⟨_,⟨w,hw,rfl⟩,hf l,hf r⟩

theorem Asc.upper_finite (hs : Asc s) {t : Set X} (ht : t.Finite)
    (h : ∀ a ∈ t, ∃ v ∈ s, a ≤ v) : ∃ v ∈ s, ∀ a ∈ t, a ≤ v := by
  induction t,ht using Set.Finite.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := hs.ne
    exact ⟨v,hv,fun _ h => h.elim⟩
  | @insert a t _ _ ih =>
    obtain ⟨v,hv,u⟩ := ih (fun x hx => h x (Set.mem_insert_of_mem _ hx))
    obtain ⟨w,hw,r⟩ := h a (Set.mem_insert _ _)
    obtain ⟨z,hz,vz,wz⟩ := hs.up hv hw
    refine ⟨z,hz,?_⟩
    rintro x (rfl|hx)
    · exact r.trans wz
    · exact (u x hx).trans vz

theorem Asc.choose_finite {ι : Type v} (hs : Asc s) {t : Set ι} (ht : t.Finite)
    (R : ι → X → Prop) (h : ∀ i ∈ t, ∃ v ∈ s, R i v)
    (up : ∀ i ∈ t, ∀ v ∈ s, ∀ w ∈ s, v ≤ w → R i v → R i w) :
    ∃ v ∈ s, ∀ i ∈ t, R i v := by
  classical
  choose f hf hg using fun i : t => h i i.property
  let := ht.to_subtype
  obtain ⟨v,hv,hv'⟩ := hs.upper_finite (Set.finite_range f)
    (by rintro _ ⟨i,rfl⟩; exact ⟨_,hf i,le_rfl⟩)
  exact ⟨v,hv,fun i hi => up i hi _ (hf ⟨i,hi⟩) _ hv
    (hv' _ ⟨⟨i,hi⟩,rfl⟩) (hg ⟨i,hi⟩)⟩

theorem Asc.max (hs : Asc s) (hf : s.Finite) : ∃ v ∈ s, IsLUB s v := by
  obtain ⟨v,hv,ub⟩ := hs.upper_finite hf (fun x hx => ⟨x,hx,le_rfl⟩)
  exact ⟨v,hv,fun {_} h => ub _ h,fun {_} h => h hv⟩

theorem compact_iff_hit [Cpo X] : Compact k ↔
    ∀ ⦃s : Set X⦄, Asc s → IsLUB s k → k ∈ s := by
  refine ⟨?_,?_⟩
  · intro h s hs hk
    obtain ⟨v,hv,e⟩ := h hs hk le_rfl
    exact (le_antisymm (hk.1 hv) e) ▸ hv
  intro h s x hs hx kx
  let f := Cpo.m.cap k
  have dir : Asc (f '' s) := by
    refine ⟨hs.ne.image f,?_⟩
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,l,r⟩ := hs.up hu hv
    exact ⟨_,⟨w,hw,rfl⟩, Cpo.m.mono kx (hx.1 hw) le_rfl l,
      Cpo.m.mono kx (hx.1 hw) le_rfl r⟩
  have lub : IsLUB (f '' s) k := by
    constructor
    · rintro _ ⟨u,hu,rfl⟩
      exact Cpo.m.l kx (hx.1 hu)
    intro z uz
    have m := Cpo.continuous hs hx le_rfl kx (fun t ht => uz ⟨t,ht,rfl⟩)
    rwa [Cpo.m.cap_left kx] at m
  obtain ⟨u,hu,eq⟩ := h dir lub
  exact ⟨u,hu,eq.ge.trans (Cpo.m.r kx (hx.1 hu))⟩

theorem Finitary.below (hf : Finitary X) (ha : Algebraic X)
    (hk : Compact k) (xk : x ≤ k) : Compact x := by
  obtain ⟨a,h,hl⟩ := (ha x).1.max ((hf k hk).subset fun _ g => g.2.trans xk)
  exact hl.unique (ha x).2 ▸ h.1

variable [Cpo X]
theorem compact_zero : Compact (Cpo.zero : X) := by
  intro s x hs _ _
  obtain ⟨v,hv⟩ := hs.ne
  exact ⟨v,hv,Cpo.bot _⟩

omit [Cpo X] in
theorem compact_finite [Finite X] (x : X) : Compact x := by
  intro s v hs hv xv
  obtain ⟨a,ha,hl⟩ := hs.max (Set.toFinite _)
  exact ⟨a,ha,xv.trans (hv.unique hl).le⟩

omit [Cpo X] in
theorem compact_mub (ha : Algebraic X) (hx : Compact x) (hy : Compact y)
    (m : Mub x y z) : Compact z := by
  obtain ⟨u,hu,xu⟩ := hx (ha z).1 (ha z).2 m.left
  obtain ⟨v,hv,yv⟩ := hy (ha z).1 (ha z).2 m.right
  obtain ⟨w,hw,uw,vw⟩ := (ha z).1.up hu hv
  exact (le_antisymm hw.2 (m.least (xu.trans uw) (yv.trans vw) hw.2)) ▸ hw.1

def PropertyM (X : Type u) [PartialOrder X] : Prop :=
  ∀ ⦃x y : X⦄, Compact x → Compact y →
    {w | Mub x y w}.Finite ∧ (∀ w, x ≤ w → y ≤ w → ∃ z, Mub x y z ∧ z ≤ w)

structure Good (X : Type u) [PartialOrder X] : Prop where
  alg : Algebraic X
  mub : PropertyM X
  fin : Finitary X

def Good.basis (h : Good X) : Basis X where
  toMeets := Cpo.m
  zero := Cpo.zero
  bot := Cpo.bot
  K := {x | Compact x}
  zero_mem := compact_zero
  down := fun {_ _} => h.fin.below h.alg
  finite := fun {_} => h.fin _
  join_mem := fun {_ _ _} => compact_mub h.alg
  alternatives := fun {_ _} hx hy => (h.mub hx hy).1

end StableBifiniteness

end

/-! ## StableBifiniteness.Stable -/
section
/-! Conditionally multiplicative maps and Berry's stable order. -/

universe u v w
namespace StableBifiniteness
open Set
scoped infixl:70 " ⊓ₛ " => Cpo.m.cap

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
  cases f
  cases g
  congr
  exact funext e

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

def StableLE (f g : X ⇒ₛ Y) : Prop :=
  (∀ x, f x ≤ g x) ∧
  ∀ ⦃x y : X⦄ ⦃z : Y⦄, x ≤ y → z ≤ f y → z ≤ g x → z ≤ f x

instance : PartialOrder (X ⇒ₛ Y) where
  le := StableLE
  le_refl _ := ⟨fun _ => le_rfl,fun _ _ _ _ _ h => h⟩
  le_trans _ _ _ a b := ⟨fun x => (a.1 x).trans (b.1 x),
    fun x y z xy zy zx => a.2 xy zy (b.2 xy (zy.trans (a.1 y)) zx)⟩
  le_antisymm _ _ h k := ext (fun x => le_antisymm (h.1 x) (k.1 x))

theorem restrict (l : f ≤ g) (xy : x ≤ y) : f x = f y ⊓ₛ g x :=
  le_antisymm (Cpo.m.lb (l.1 y) (g.mono xy) (f.mono xy) (l.1 x))
    (l.2 xy (Cpo.m.l (l.1 y) (g.mono xy)) (Cpo.m.r (l.1 y) (g.mono xy)))

theorem stable_iff : f ≤ g ↔ (∀ x, f x ≤ g x) ∧
    ∀ ⦃x y⦄, x ≤ y → f x = f y ⊓ₛ g x := by
  refine ⟨fun h => ⟨h.1,fun _ _ e => restrict h e⟩, ?_⟩
  rintro ⟨le,e⟩
  refine ⟨le,?_⟩
  intro x y z xy zy zx
  exact (Cpo.m.lb (le y) (g.mono xy) zy zx).trans (e xy).ge

theorem below (fh : f ≤ h) (gh : g ≤ h) (fg : ∀ x, f x ≤ g x) : f ≤ g :=
  ⟨fg,fun x _ _ xy zy zx => fh.2 xy zy (zx.trans (gh.1 x))⟩

theorem agree (fh : f ≤ h) (gh : g ≤ h) (xy : x ≤ y)
    (e : f y = g y) : f x = g x := by
  rw [restrict fh xy,restrict gh xy,e]

def ident (X : Type u) [PartialOrder X] [Cpo X] : X ⇒ₛ X where
  val := id
  mono := monotone_id
  cont := fun _ _ _ _ l h => l.2 (fun {_} h' => h _ h')
  stable := fun _ _ _ _ hx hy => Cpo.m.lb hx hy

def const (X : Type u) [PartialOrder X] [Cpo X] (a : Y) : X ⇒ₛ Y where
  val := fun _ => a
  mono := fun _ _ _ => le_rfl
  cont := by
    intro _ _ _ hs _ h
    obtain ⟨x,hx⟩ := hs.ne
    exact h x hx
  stable := fun _ _ _ _ _ _ h _ => h

@[simp] theorem ident_app (x : X) : ident X x = x := rfl
@[simp] theorem const_app (a : Y) (x : X) : const X a x = a := rfl

theorem const_le {a : Y} (h : ∀ x, a ≤ f x) : const X a ≤ f :=
  ⟨h,fun _ _ _ _ h' _ => h'⟩

theorem bottom_le (f : X ⇒ₛ Y) : const X Cpo.zero ≤ f := const_le (fun _ => Cpo.bot _)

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

@[simp] theorem comp_app (f : Y ⇒ₛ Z) (g : X ⇒ₛ Y) (x : X) :
    f.comp g x = f (g x) := rfl

theorem post_mono (k : Y ⇒ₛ Z) (e : f ≤ g) : k.comp f ≤ k.comp g := by
  refine ⟨fun x => k.mono (e.1 x),?_⟩
  intro x y z xy l r
  change z ≤ k (f x)
  rw [restrict e xy]
  exact k.stable (e.1 y) (g.mono xy) l r

theorem pre_mono (k : Z ⇒ₛ X) (e : f ≤ g) : f.comp k ≤ g.comp k :=
  ⟨fun x => e.1 (k x),fun _ _ _ xy l r => e.2 (k.mono xy) l r⟩

end Hom

end StableBifiniteness

end

/-! ## StableBifiniteness.Space -/
section
/-!
The meet-cpo of stable maps. All directed suprema and compatible
meets are proved pointwise, rather than assumed about the hom object.
-/
universe u v w
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} {Z : Type w} [PartialOrder X]
    [PartialOrder Y] [PartialOrder Z] [Cpo X] [Cpo Y] [Cpo Z]

omit [Cpo X] in
theorem cap_lub₂ {s : Set X} {a b w t : Y} {f g : X → Y}
    (hs : Asc s) (mf : Monotone f) (mg : Monotone g)
    (ha : IsLUB (f '' s) a) (hb : IsLUB (g '' s) b) (aw : a ≤ w) (bw : b ≤ w)
    (h : ∀ x ∈ s, f x ⊓ₛ g x ≤ t) : a ⊓ₛ b ≤ t := by
  apply Cpo.continuous (hs.image mg) hb bw aw
  rintro _ ⟨x,hx,rfl⟩
  have gx := (hb.1 ⟨x,hx,rfl⟩).trans bw
  rw [Cpo.m.swap aw gx]
  apply Cpo.continuous (hs.image mf) ha aw gx
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,xz,yz⟩ := hs.up hx hy
  have fz := (ha.1 ⟨z,hz,rfl⟩).trans aw
  have gz := (hb.1 ⟨z,hz,rfl⟩).trans bw
  rw [Cpo.m.swap gx ((mf yz).trans fz)]
  exact (Cpo.m.mono fz gz (mf yz) (mg xz)).trans (h z hz)

namespace Hom
variable {F : Set (X ⇒ₛ Y)} {f g h : X ⇒ₛ Y}

def app (x : X) (f : X ⇒ₛ Y) := f x

theorem app_mono (x : X) : Monotone (app x : (X ⇒ₛ Y) → Y) :=
  fun _ _ h => h.1 x

theorem lub_of_point (hd : Asc F)
    (ha : ∀ x, IsLUB (app x '' F) (h x)) : IsLUB F h := by
  have ub : ∀ f ∈ F, ∀ x, f x ≤ h x := fun f hf x => (ha x).1 ⟨f,hf,rfl⟩
  constructor
  · intro f hf
    refine ⟨ub f hf,?_⟩
    intro x y z xy zf zh
    have fy := ub f hf y
    refine (Cpo.m.lb fy (h.mono xy) zf zh).trans ?_
    apply Cpo.continuous (hd.image (app_mono x)) (ha x) (h.mono xy) fy
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨k,_,fk,gk⟩ := hd.up hf hg
    have gx := (ub g hg x).trans (h.mono xy)
    exact fk.2 xy (Cpo.m.l fy gx) ((Cpo.m.r fy gx).trans (gk.1 x))
  intro k hk
  have uh : ∀ x, h x ≤ k x := by
    intro x
    apply (ha x).2
    rintro _ ⟨g,hg,rfl⟩
    exact (hk hg).1 x
  refine ⟨uh,?_⟩
  intro x y z xy zh zk
  refine (Cpo.m.lb (k.mono xy) (uh y) zk zh).trans ?_
  apply Cpo.continuous (hd.image (app_mono y)) (ha y) (uh y) (k.mono xy)
  rintro _ ⟨g,hg,rfl⟩
  have gy := (hk hg).1 y
  exact ((hk hg).2 xy (Cpo.m.r (k.mono xy) gy) (Cpo.m.l (k.mono xy) gy)).trans (ub g hg x)

theorem directed_sup (hd : Asc F) :
    ∃ h : X ⇒ₛ Y, IsLUB F h ∧ ∀ x, IsLUB (app x '' F) (h x) := by
  choose u hu using fun x => Cpo.complete (hd.image (app_mono x))
  have ub : ∀ f ∈ F, ∀ x, f x ≤ u x := fun f hf x => (hu x).1 ⟨f,hf,rfl⟩
  have mon : Monotone u := by
    intro x y xy
    apply (hu x).2
    rintro _ ⟨f,hf,rfl⟩
    exact (f.mono xy).trans (ub f hf y)
  let h : X ⇒ₛ Y :=
    { val := u
      mono := mon
      cont := by
        intro s v b hs hv h
        apply (hu v).2
        rintro _ ⟨f,hf,rfl⟩
        exact f.cont hs hv fun t ht => (ub f hf t).trans (h t ht)
      stable := by
        intro x y w z xw yw zx zy
        refine (Cpo.m.lb (mon xw) (mon yw) zx zy).trans ?_
        apply cap_lub₂ hd (app_mono x) (app_mono y) (hu x) (hu y) (mon xw) (mon yw)
        intro f hf
        exact (f.cap xw yw).ge.trans (ub f hf _) }
  exact ⟨h,lub_of_point hd hu,hu⟩

theorem point (hd : Asc F) (hl : IsLUB F h) (x : X) :
    IsLUB (app x '' F) (h x) := by
  obtain ⟨u,hu,eq⟩ := directed_sup hd
  rw [hl.unique hu]
  exact eq x

def meetBelow (fh : f ≤ h) (gh : g ≤ h) : X ⇒ₛ Y where
  val := fun x => f x ⊓ₛ g x
  mono := fun _ y e => Cpo.m.mono (fh.1 y) (gh.1 y) (f.mono e) (g.mono e)
  cont := fun _ x _ hs hx => cap_lub₂ hs f.mono g.mono (f.lub hs hx) (g.lub hs hx)
    (fh.1 x) (gh.1 x)
  stable := by
    intro x y w z xw yw zx zy
    exact Cpo.m.lb (fh.1 _) (gh.1 _)
      (f.stable xw yw (zx.trans (Cpo.m.l (fh.1 x) (gh.1 x)))
        (zy.trans (Cpo.m.l (fh.1 y) (gh.1 y))))
      (g.stable xw yw (zx.trans (Cpo.m.r (fh.1 x) (gh.1 x)))
        (zy.trans (Cpo.m.r (fh.1 y) (gh.1 y))))

theorem meetBelow_le (fh : f ≤ h) (gh : g ≤ h) : meetBelow fh gh ≤ h := by
  refine ⟨fun x => (Cpo.m.l (fh.1 x) (gh.1 x)).trans (fh.1 x),?_⟩
  intro x y z xy zy zx
  exact Cpo.m.lb (fh.1 x) (gh.1 x)
    (fh.2 xy (zy.trans (Cpo.m.l (fh.1 y) (gh.1 y))) zx)
    (gh.2 xy (zy.trans (Cpo.m.r (fh.1 y) (gh.1 y))) zx)

noncomputable def meets (X : Type u) (Y : Type v)
    [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y] : Meets (X ⇒ₛ Y) := by
  classical
  let c := fun f g : X ⇒ₛ Y =>
    if e : Compatible f g then meetBelow e.choose_spec.1 e.choose_spec.2 else const X Cpo.zero
  refine ⟨c,?_⟩
  intro t f g h fh gh
  have he : Compatible f g := ⟨h,fh,gh⟩
  change t ≤ (if e : Compatible f g then _ else _) ↔ _
  rw [dite_eq_left he]
  have e : meetBelow he.choose_spec.1 he.choose_spec.2 = meetBelow fh gh := ext fun _ => rfl
  rw [e]
  have l := below (meetBelow_le fh gh) fh (fun x => Cpo.m.l (fh.1 x) (gh.1 x))
  have r := below (meetBelow_le fh gh) gh (fun x => Cpo.m.r (fh.1 x) (gh.1 x))
  exact ⟨fun h => ⟨h.trans l,h.trans r⟩,fun a => below (a.1.trans fh) (meetBelow_le fh gh)
    fun x => Cpo.m.lb (fh.1 x) (gh.1 x) (a.1.1 x) (a.2.1 x)⟩

theorem meets_app (fh : f ≤ h) (gh : g ≤ h) (x : X) :
    (meets X Y).cap f g x = f x ⊓ₛ g x := by
  classical
  have he : Compatible f g := ⟨h,fh,gh⟩
  simp only [meets,dite_eq_left he]
  rfl

noncomputable instance space : Cpo (X ⇒ₛ Y) where
  m := meets X Y
  zero := const X Cpo.zero
  bot := bottom_le
  complete := fun _ hs => (directed_sup hs).imp fun _ e => e.1
  continuous := by
    intro F f g h t hd hf fh gh u
    let V := (fun a => (meets X Y).cap g a) '' F
    have dir : Asc V := by
      refine ⟨hd.ne.image _,?_⟩
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      obtain ⟨k,hk,ak,bk⟩ := hd.up ha hb
      exact ⟨_,⟨k,hk,rfl⟩,(meets X Y).mono gh ((hf.1 hk).trans fh) le_rfl ak,
        (meets X Y).mono gh ((hf.1 hk).trans fh) le_rfl bk⟩
    obtain ⟨k,hk,pointK⟩ := directed_sup dir
    have kt : k ≤ t := hk.2 (by rintro _ ⟨a,ha,rfl⟩;exact u a ha)
    have e : (meets X Y).cap g f = k := by
      apply ext
      intro x
      rw [meets_app gh fh]
      apply le_antisymm
      · apply Cpo.continuous (hd.image (app_mono x)) (point hd hf x) (fh.1 x) (gh.1 x)
        rintro _ ⟨a,ha,rfl⟩
        have hax := meets_app gh ((hf.1 ha).trans fh) x
        exact hax.ge.trans ((hk.1 ⟨a,ha,rfl⟩).1 x)
      · apply (pointK x).2
        rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
        exact ((meets X Y).mono gh fh le_rfl (hf.1 ha)).1 x |>.trans (meets_app gh fh x).le
    exact e.le.trans kt

theorem meet_app (fh : f ≤ h) (gh : g ≤ h) (x : X) :
    (f ⊓ₛ g) x = f x ⊓ₛ g x := meets_app fh gh x

@[simp] theorem zero_app (x : X) :
    (Cpo.zero : X ⇒ₛ Y) x = Cpo.zero := rfl

end Hom
end StableBifiniteness

end

/-! ## StableBifiniteness.Retract -/
noncomputable section
/-! Functoriality for stable retracts and the finite-ideal transfer. -/
universe u v w r
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type r}
    [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [PartialOrder V]
    [Cpo X] [Cpo Y] [Cpo Z] [Cpo V]

namespace Hom

def applyAt (x : X) : (X ⇒ₛ Y) ⇒ₛ Y where
  val := app x
  mono := app_mono x
  cont := fun _ _ _ hs hx h => (point hs hx x).2
    (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)
  stable := fun _ _ _ _ l r u v =>
    (Cpo.m.lb (l.1 x) (r.1 x) u v).trans (meet_app l r x).ge

/-- Assemble a stably monotone family from its pointwise stable maps. -/
def family (F : X → Y ⇒ₛ Z) (e : Monotone F) (ev : Y → X ⇒ₛ Z)
    (he : ∀ x y, F x y = ev y x) : X ⇒ₛ Y ⇒ₛ Z where
  val := F
  mono := e
  cont := by
    intro s x t hs hx h
    have eq : IsLUB (F '' s) (F x) := by
      apply lub_of_point (hs.image e)
      intro y
      rw [Set.image_image,he]
      have q : (fun a => app y (F a)) = (ev y).val := funext (fun a => he a y)
      rw [q]
      exact (ev y).lub hs hx
    exact eq.2 (by rintro _ ⟨v,hv,rfl⟩;exact h v hv)
  stable := by
    intro a b w t aw bw ta tb
    apply below (ta.trans (e aw)) (e ((Cpo.m.l aw bw).trans aw))
    intro y
    rw [he]
    exact (ev y).stable aw bw ((ta.1 y).trans (he a y).le) ((tb.1 y).trans (he b y).le)

def pre (k : X ⇒ₛ Y) : (Y ⇒ₛ Z) ⇒ₛ X ⇒ₛ Z :=
  family (fun f => f.comp k) (fun _ _ => pre_mono k) (fun x => applyAt (k x))
    (fun _ _ => rfl)

def post (k : Y ⇒ₛ Z) : (X ⇒ₛ Y) ⇒ₛ X ⇒ₛ Z :=
  family (fun f => k.comp f) (fun _ _ => post_mono k) (fun x => k.comp (applyAt x))
    (fun _ _ => rfl)

def constants (X : Type u) [PartialOrder X] [Cpo X] : Y ⇒ₛ X ⇒ₛ Y :=
  family (fun y => const X y) (fun _ _ e => const_le fun _ => e)
    (fun _ => ident Y) (fun _ _ => rfl)

end Hom

structure Retract (X : Type u) (Y : Type v) [PartialOrder X] [PartialOrder Y]
    [Cpo X] [Cpo Y] where
  i : X ⇒ₛ Y
  r : Y ⇒ₛ X
  ri : ∀ x, r (i x) = x

namespace Retract

def refl (X : Type u) [PartialOrder X] [Cpo X] : Retract X X :=
  ⟨Hom.ident X,Hom.ident X,fun _ => rfl⟩

def trans (p : Retract X Y) (q : Retract Y Z) : Retract X Z where
  i := q.i.comp p.i
  r := p.r.comp q.r
  ri x := by simp only [Hom.comp_app,q.ri,p.ri]

def arrow (p : Retract X Y) (q : Retract Z V) :
    Retract (X ⇒ₛ Z) (Y ⇒ₛ V) where
  i := (Hom.post q.i).comp (Hom.pre p.r)
  r := (Hom.post q.r).comp (Hom.pre p.i)
  ri f := by
    apply Hom.ext
    intro x
    change q.r (q.i (f (p.r (p.i x)))) = _
    rw [p.ri,q.ri]

def constant (Y : Type v) [PartialOrder Y] [Cpo Y] : Retract X (Y ⇒ₛ X) :=
  ⟨Hom.constants Y,Hom.applyAt Cpo.zero,fun _ => rfl⟩

end Retract

abbrev End (X : Type u) [PartialOrder X] [Cpo X] := X ⇒ₛ X

/-- A stable subidentity with finite principal ideal fixing a prescribed
finite family of compact arguments, as in Lemma 3.1. -/
def Approx (X : Type u) [PartialOrder X] [Cpo X] : Prop :=
  ∀ S : Set X, S.Finite → (∀ a ∈ S, Compact a) →
  ∃ P : End X, P ≤ Hom.ident X ∧ (Iic P).Finite ∧ ∀ a ∈ S, P a = a

/-- The same argument below an arbitrary endomap, for use at a varying bottom. -/
def ApproxAt (X : Type u) [PartialOrder X] [Cpo X] : Prop :=
  ∀ (R : End X) (S : Set X), S.Finite → (∀ a ∈ S, Compact a) →
    (∀ a ∈ S, R a = a) →
    ∃ P : End X, P ≤ R ∧ (Iic P).Finite ∧ ∀ a ∈ S, P a = a

theorem approxAt_retract (p : Retract X Y) (alg : Algebraic (End Y))
    (fin : Finitary (End Y)) : ApproxAt X := by
  intro R S hs cs rs
  let q := p.arrow p
  let g := q.i R
  let A := Appr g
  have dir : Asc A := (alg g).1
  have lub : IsLUB A g := (alg g).2
  have atx : ∀ x ∈ S, ∃ f ∈ A, x ≤ q.r f x := by
    intro x hx
    have hu := Hom.point (dir.image q.r.mono) (q.r.lub dir lub) x
    have eg : q.r g = R := q.ri _
    rw [eg,rs x hx] at hu
    obtain ⟨_,⟨_,⟨f,hf,rfl⟩,rfl⟩,e⟩ := cs x hx (Asc.image (dir.image q.r.mono)
      (Hom.app_mono x)) hu le_rfl
    exact ⟨f,hf,e⟩
  obtain ⟨f,hf,fix⟩ := dir.choose_finite hs (fun x f => x ≤ q.r f x) atx
    (fun x _ _ _ _ _ e h => h.trans ((q.r.mono e).1 x))
  have le : q.r f ≤ R := (q.r.mono hf.2).trans (q.ri _).le
  refine ⟨q.r f,le,?_,fun a ha => le_antisymm ((le.1 a).trans (rs a ha).le) (fix a ha)⟩
  apply ((fin f hf.1).image q.r).subset
  intro v hv
  have iv : q.i v ≤ g := q.i.mono (le_trans hv le)
  refine ⟨f ⊓ₛ q.i v,Cpo.m.l hf.2 iv,?_⟩
  rw [q.r.cap hf.2 iv,q.ri,Cpo.m.cap_right (show v ≤ q.r f from hv)]

theorem approx_retract (p : Retract X Y) (alg : Algebraic (End Y))
    (fin : Finitary (End Y)) : Approx X :=
  fun S hs cs => approxAt_retract p alg fin (Hom.ident X) S hs cs (fun _ _ => rfl)

theorem fixed_below {P : End X} {a b : X} (hp : P ≤ Hom.ident X)
    (ab : a ≤ b) (fix : P b = b) : P a = a :=
  le_antisymm (hp.1 a) (hp.2 ab (ab.trans fix.ge) le_rfl)

theorem fixed_mub {P : End X} {a b w : X} (hp : P ≤ Hom.ident X)
    (m : Mub a b w) (ha : P a = a) (hb : P b = b) : P w = w :=
  le_antisymm (hp.1 w) (m.least (ha.ge.trans (P.mono m.left))
    (hb.ge.trans (P.mono m.right)) (hp.1 w))

end StableBifiniteness

end

/-! ## StableBifiniteness.Step -/
noncomputable section
/-! Finite meet orders, compact thresholds and the two-element test object. -/
universe u v
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]

abbrev finiteDomain [Finite X] (o : X) (bot : ∀ x, o ≤ x) (m : Meets X) : Cpo X where
  zero := o
  bot := bot
  m := m
  complete := by
    intro s hs
    obtain ⟨x,_,l⟩ := hs.max (Set.toFinite _)
    exact ⟨x,l⟩
  continuous := by
    intro s x y w t hs l _ _ h
    obtain ⟨v,hv,lv⟩ := hs.max (Set.toFinite _)
    exact h _ (lv.unique l ▸ hv)

abbrev finiteLatticeDomain (X : Type u) [SemilatticeInf X] [OrderBot X] [Finite X] :
    Cpo X :=
  finiteDomain ⊥ (fun _ => bot_le) ⟨(· ⊓ ·),fun {_ _ _ _} _ _ => le_inf_iff⟩

instance two : Cpo Bool := finiteLatticeDomain Bool

variable [Cpo X] [Cpo Y] {x y : X} {a b : Y}

def finiteHom [Finite X] (f : X → Y) (mono : Monotone f)
    (cm : ∀ ⦃x y w : X⦄ ⦃z : Y⦄, x ≤ w → y ≤ w →
      z ≤ f x → z ≤ f y → z ≤ f (x ⊓ₛ y)) : X ⇒ₛ Y where
  val := f
  mono := mono
  cont := by
    intro s x b hs l h
    obtain ⟨v,hv,lv⟩ := hs.max (Set.toFinite _)
    exact h _ (lv.unique l ▸ hv)
  stable := cm

theorem compact_test {f : X ⇒ₛ Y} {S : Set X} (hs : S.Finite)
    (h : ∀ x ∈ S, Compact (f x))
    (detect : ∀ g ≤ f, (∀ x ∈ S, f x ≤ g x) → f ≤ g) : Compact f := by
  apply compact_iff_hit.mpr
  intro F hd hl
  have lift : ∀ x ∈ S, ∃ g ∈ F, f x ≤ g x := by
    intro x hx
    obtain ⟨_,⟨g,hg,rfl⟩,e⟩ := h x hx (hd.image (Hom.app_mono x)) (Hom.point hd hl x) le_rfl
    exact ⟨g,hg,e⟩
  obtain ⟨g,hg,fix⟩ := hd.choose_finite hs (fun x g => f x ≤ g x) lift
    fun x _ _ _ _ _ e h => h.trans (e.1 x)
  exact (le_antisymm (hl.1 hg) (detect g (hl.1 hg) fix)) ▸ hg

theorem compact_values [Finite X] (f : X ⇒ₛ Y) (h : ∀ x, Compact (f x)) :
    Compact f :=
  compact_test Set.finite_univ (fun x _ => h x) fun _ l e =>
    Hom.below le_rfl l (fun x => e x (Set.mem_univ _))

open Classical in
def threshold (k : Compact x) (l : a ≤ b) : X ⇒ₛ Y where
  val := fun t => if x ≤ t then b else a
  mono := by
    intro s t st
    dsimp only
    by_cases h : x ≤ s
    · rw [ite_eq_left h,ite_eq_left (h.trans st)]
    rw [ite_eq_right h]
    split
    · exact l
    · exact le_rfl
  cont := by
    intro s t r hs ht h
    by_cases e : x ≤ t
    · obtain ⟨v,hv,xv⟩ := k hs ht e
      rw [ite_eq_left e]
      exact (ite_eq_left xv : (if x ≤ v then b else a) = b).ge.trans (h v hv)
    obtain ⟨v,hv⟩ := hs.ne
    have e' : ¬ x ≤ v := fun a => e (a.trans (ht.1 hv))
    rw [ite_eq_right e]
    exact (ite_eq_right e' : (if x ≤ v then b else a) = a).ge.trans (h v hv)
  stable := by
    intro s t w z sw tw zs zt
    by_cases e : x ≤ s
    · by_cases h : x ≤ t
      · rw [ite_eq_left (Cpo.m.lb sw tw e h)]
        rwa [ite_eq_left e] at zs
      rw [ite_eq_right (fun q => h (q.trans (Cpo.m.r sw tw)))]
      rwa [ite_eq_right h] at zt
    rw [ite_eq_right (fun q => e (q.trans (Cpo.m.l sw tw)))]
    rwa [ite_eq_right e] at zs

theorem high (k : Compact x) (l : a ≤ b) {t : X} (h : x ≤ t) :
    threshold k l t = b := by simp only [threshold,ite_eq_left h]

theorem low (k : Compact x) (l : a ≤ b) {t : X} (h : ¬ x ≤ t) :
    threshold k l t = a := by simp only [threshold,ite_eq_right h]

theorem threshold_compact (k : Compact x) (l : a ≤ b)
    (ha : Compact a) (hb : Compact b) : Compact (threshold k l) := by
  apply compact_test (Set.finite_singleton x |>.insert Cpo.zero)
  · intro t _
    by_cases h : x ≤ t
    · rwa [high k l h]
    · rwa [low k l h]
  intro g hg h
  apply Hom.below le_rfl hg
  intro t
  by_cases xt : x ≤ t
  · have hx := h x (Set.mem_insert_of_mem _ (Set.mem_singleton x))
    rw [high k l le_rfl] at hx
    rw [high k l xt]
    exact hx.trans (g.mono xt)
  have ho := h _ (Set.mem_insert _ _)
  rw [low k l (fun e => xt (e.trans (Cpo.bot _)))] at ho
  rw [low k l xt]
  exact ho.trans (g.mono (Cpo.bot _))

def step (k : Compact x) (a : Y) : X ⇒ₛ Y := threshold k (Cpo.bot a)

theorem step_high (k : Compact x) (a : Y) {t : X} (h : x ≤ t) :
    step k a t = a := high k _ h

theorem step_low (k : Compact x) (a : Y) {t : X} (h : ¬ x ≤ t) :
    step k a t = Cpo.zero := low k _ h

theorem step_compact (k : Compact x) (h : Compact a) :
    Compact (step k a) := threshold_compact k _ compact_zero h

theorem step_le (k : Compact x) {f : X ⇒ₛ Y} (l : a ≤ f x)
    (h : ∀ t, Compatible t x → ¬ x ≤ t → a ⊓ₛ f t ≤ Cpo.zero) :
    step k a ≤ f := by
  constructor
  · intro t
    by_cases e : x ≤ t
    · rw [step_high k a e]
      exact l.trans (f.mono e)
    rw [step_low k a e]
    exact Cpo.bot _
  intro s t z st zt zs
  by_cases e : x ≤ s
  · rw [step_high k a e]
    rwa [step_high k a (e.trans st)] at zt
  rw [step_low k a e]
  by_cases d : x ≤ t
  · rw [step_high k a d] at zt
    exact (Cpo.m.lb (l.trans (f.mono d)) (f.mono st) zt zs).trans
      (h s ⟨t,st,d⟩ e)
  rwa [step_low k a d] at zt

theorem compact_const (X : Type u) [PartialOrder X] [Cpo X] (h : Compact a) :
    Compact (Hom.const X a) := by
  have eq : Hom.const X a = step (compact_zero (X := X)) a :=
    Hom.ext fun t => (step_high compact_zero a (Cpo.bot t)).symm
  rw [eq]
  exact step_compact _ h

def two_retract (k : Compact x) (nonzero : ¬ x ≤ Cpo.zero) : Retract Bool X where
  i := threshold (compact_finite true) (Cpo.bot x)
  r := threshold k (show false ≤ true by decide)
  ri := by
    rintro (_|_)
    · rw [low _ _ (show ¬ true ≤ false by decide),low _ _ nonzero]
    · rw [high _ _ le_rfl,high _ _ le_rfl]

end StableBifiniteness

end

/-! ## StableBifiniteness.Atlas -/
noncomputable section
/-! Available cuts and regions of a diagram.  Using predicates constant
across edges avoids any choice of paths in the connectedness condition. -/
universe u
namespace StableBifiniteness
open Set

variable {V : Type} {D : Type u} [PartialOrder D]

def Touch (A B : Set V) : Prop := ∃ v, v ∈ A ∧ v ∈ B

theorem Touch.swap {A B : Set V} : Touch A B → Touch B A := by
  rintro ⟨v,a,b⟩
  exact ⟨v,b,a⟩

def Shared {ι : Type} (F : ι → Set V) (i : V) := ∀ t, i ∈ F t

def Helly (ok : Set V → Prop) : Prop :=
  ∀ {ι : Type} (F : ι → Set V), (∀ t, ok (F t)) → (∀ t s, Touch (F t) (F s)) →
    ∃ i, Shared F i

def Connected (ok : Set V → Prop) (edge : V → V → D → Prop) : Prop :=
  ∀ {ι : Type} (F : ι → Set V), (∀ t, ok (F t)) → ∀ P : V → Prop,
    (∀ i j d, edge i j d → Shared F i → Shared F j → (P i ↔ P j)) →
    ∀ i j, Shared F i → Shared F j → (P i ↔ P j)

def Supported (X : Diagram D) (A : Set X.V) (z : X.V → D) :=
  X.sat z ∧ ∀ i, i ∉ A → z i = X.w i

structure Atlas (X : Diagram D) where
  ok : Set X.V → Prop
  empty : ok ∅
  all : ok univ
  helly : Helly ok
  edge : X.V → X.V → D → Prop
  symm : ∀ {i j d}, edge i j d → edge j i d
  below : ∀ {i j d}, edge i j d → d ≤ X.w j
  top : X.sat X.w
  bound : ∀ {z}, X.sat z → z ≤ X.w
  valid : ∀ {z}, X.sat z → ∀ ⦃i j d⦄, edge i j d → ∀ x, x ≤ d → (x ≤ z i ↔ x ≤ z j)
  solve : ∀ {z}, z ≤ X.w →
    (∀ i j d, edge i j d → ∀ x, x ≤ d → (x ≤ z i ↔ x ≤ z j)) → X.sat z
  tight : ∀ {i j d}, edge i j d → d = X.w j ∨
    ∃ A, ok A ∧ i ∉ A ∧ j ∈ A ∧ ∃ z, Supported X A z ∧ z j = d
  conn : Connected ok edge

theorem helly_point (ok : Set Unit → Prop) : Helly ok := by
  intro ι F _ h
  refine ⟨(),fun t => ?_⟩
  obtain ⟨⟨⟩,h,_⟩ := h t t
  exact h

def pointAtlas (w : D) : Atlas (single w) where
  ok := fun _ => True
  empty := trivial
  all := trivial
  helly := by intro ι; exact @helly_point (fun _ => True) ι
  edge := fun _ _ _ => False
  symm := fun e => e
  below := fun e => e.elim
  top := le_rfl
  bound := by intro z hz i; cases i; exact hz
  valid := fun _ _ _ _ e => e.elim
  solve := fun h _ => h ()
  tight := fun e => e.elim
  conn := by intro ι F _ P _ i j _ _; cases i; cases j; rfl

namespace Atlas

variable {X Y : Diagram D} (L : Atlas X) (R : Atlas Y) (a : X.V) (b : Y.V) (e : D)

def joined (U : Set (X.V ⊕ Y.V)) : Prop :=
  L.ok (Sum.inl ⁻¹' U) ∧ R.ok (Sum.inr ⁻¹' U) ∧
    ((Sum.inl ⁻¹' U).Nonempty → (Sum.inr ⁻¹' U).Nonempty → Sum.inl a ∈ U ∧ Sum.inr b ∈ U)

inductive gluedEdge : (X.V ⊕ Y.V) → (X.V ⊕ Y.V) → D → Prop where
  | left {i j d} : L.edge i j d → gluedEdge (.inl i) (.inl j) d
  | right {i j d} : R.edge i j d → gluedEdge (.inr i) (.inr j) d
  | cross : gluedEdge (.inl a) (.inr b) e
  | back : gluedEdge (.inr b) (.inl a) e

theorem helly_joined : Helly (joined L R a b) := by
  intro ι F good pair
  by_cases h : ∀ t, (Sum.inl ⁻¹' F t).Nonempty
  · obtain ⟨x,hx⟩ := L.helly (fun t => Sum.inl ⁻¹' F t) (fun t => (good t).1) (by
      intro t s
      obtain ⟨i,ht,hs⟩ := pair t s
      cases i with
      | inl i => exact ⟨i,ht,hs⟩
      | inr i => exact ⟨a,((good t).2.2 (h t) ⟨i,ht⟩).1,
          ((good s).2.2 (h s) ⟨i,hs⟩).1⟩)
    exact ⟨.inl x,hx⟩
  obtain ⟨t,nt⟩ := Classical.not_forall.mp h
  have r : ∀ s, (Sum.inr ⁻¹' F s).Nonempty := by
    intro s
    obtain ⟨i,ht,hs⟩ := pair t s
    cases i with
    | inl i => exact (nt ⟨i,ht⟩).elim
    | inr i => exact ⟨i,hs⟩
  obtain ⟨x,hx⟩ := R.helly (fun s => Sum.inr ⁻¹' F s) (fun s => (good s).2.1) (by
    intro u s
    obtain ⟨i,hu,hs⟩ := pair u s
    cases i with
    | inr i => exact ⟨i,hu,hs⟩
    | inl i => exact ⟨b,((good u).2.2 ⟨i,hu⟩ (r u)).2,
        ((good s).2.2 ⟨i,hs⟩ (r s)).2⟩)
  exact ⟨.inr x,hx⟩

theorem conn_joined : Connected (joined L R a b) (gluedEdge L R a b e) := by
  intro ι F good P step
  have hl := L.conn (fun t => Sum.inl ⁻¹' F t) (fun t => (good t).1)
    (fun i => P (.inl i)) (fun i j d h => step _ _ _ (.left h))
  have hr := R.conn (fun t => Sum.inr ⁻¹' F t) (fun t => (good t).2.1)
    (fun i => P (.inr i)) (fun i j d h => step _ _ _ (.right h))
  have cr : ∀ i j, Shared F (.inl i) → Shared F (.inr j) → (P (.inl i) ↔ P (.inr j)) := by
    intro i j hi hj
    have ha : Shared F (.inl a) := fun t => ((good t).2.2 ⟨i,hi t⟩ ⟨j,hj t⟩).1
    have hb : Shared F (.inr b) := fun t => ((good t).2.2 ⟨i,hi t⟩ ⟨j,hj t⟩).2
    exact (hl i a hi ha).trans ((step _ _ _ .cross ha hb).trans (hr b j hb hj))
  rintro (i|i) (j|j) hi hj
  · exact hl i j hi hj
  · exact cr i j hi hj
  · exact (cr j i hj hi).symm
  · exact hr i j hi hj

end Atlas
end StableBifiniteness

end

/-! ## StableBifiniteness.Faces -/
noncomputable section
/-! The finite coherence space of allowed supports.
Each support represents all sections which are top off that support. -/
universe u
namespace StableBifiniteness
open Set

abbrev Faces {I : Type} (R : I → I → Prop) :=
  {s : Set I // ∀ i ∈ s, ∀ j ∈ s, R i j}

namespace Faces
variable {I : Type} {R : I → I → Prop}

def inter (s t : Faces R) : Faces R :=
  ⟨s.val ∩ t.val,fun i hi j hj => s.property i hi.1 j hj.1⟩

instance [Finite I] : Cpo (Faces R) :=
  finiteDomain ⟨∅,fun _ h => h.elim⟩ (fun _ => Set.empty_subset _) ⟨inter, by
    intro s a b w _ _
    exact ⟨fun e => ⟨fun _ h => (e h).1,fun _ h => (e h).2⟩,
      fun ⟨l,r⟩ _ h => ⟨l h,r h⟩⟩⟩
end Faces

variable {D : Type u} [PartialOrder D] {X : Diagram D}

theorem bounded_inf [Cpo D] {w : D} (hw : (Iic w).Finite) (S : Set D) (h : S ⊆ Iic w) :
    ∃ d, ∀ x, x ≤ d ↔ x ≤ w ∧ ∀ y ∈ S, x ≤ y := by
  have f := hw.subset h
  induction S,f using Set.Finite.induction_on with
  | empty => exact ⟨w,fun x => ⟨fun e => ⟨e,fun _ l => l.elim⟩,fun e => e.1⟩⟩
  | @insert a s _ _ ih =>
    obtain ⟨d,m⟩ := ih (fun _ l => h (Or.inr l))
    have dw := ((m d).mp le_rfl).1
    have aw : a ≤ w := h (Set.mem_insert _ _)
    refine ⟨d ⊓ₛ a,fun x => ?_⟩
    rw [Cpo.m.le_cap dw aw,m]
    constructor
    · rintro ⟨⟨xw,u⟩,xa⟩
      refine ⟨xw,?_⟩
      rintro y (rfl|hy)
      · exact xa
      · exact u y hy
    · rintro ⟨xw,l⟩
      exact ⟨⟨xw,fun y hy => l y (Or.inr hy)⟩,l _ (Or.inl rfl)⟩

namespace Atlas
variable (A : Atlas X)

abbrev Token := {U : Set X.V // A.ok U ∧ U.Nonempty}
def cohere (s t : A.Token) : Prop := Touch s.val t.val
abbrev T := Faces A.cohere

def facet (i : X.V) : A.T :=
  ⟨{u | i ∈ u.val},fun _ hu _ hv => ⟨i,hu,hv⟩⟩

theorem inside (S : A.T) : ∃ i, S ≤ A.facet i := by
  obtain ⟨i,hi⟩ := A.helly (fun t : S.val => t.val.val) (fun t => t.val.property.1)
    (fun t s => S.property _ t.property _ s.property)
  exact ⟨i,fun u hu => hi ⟨u,hu⟩⟩

def Fits (S : A.T) (v : X.V) (x : D) : Prop :=
  x ≤ X.w v ∧ ∀ t : A.Token, t ∉ S.val → ∀ z, Supported X t.val z → x ≤ z v

variable {A} {i j : X.V} {d x : D} {S U : A.T}

theorem Fits.mono (h : A.Fits S i x) (su : S ≤ U) : A.Fits U i x :=
  ⟨h.1,fun t n => h.2 t (fun u => n (su u))⟩

theorem Fits.narrow (h : A.Fits S j x) (hi : S ≤ A.facet i)
    (e : A.edge i j d) : x ≤ d := by
  rcases A.tight e with rfl|⟨V,hV,ni,hj,z,hz,eq⟩
  · exact h.1
  let t : A.Token := ⟨V,hV,j,hj⟩
  exact (h.2 t (fun u => ni (hi u)) z hz).trans eq.le

theorem Fits.move (h : A.Fits S j x) (hi : S ≤ A.facet i)
    (e : A.edge i j d) : A.Fits S i x := by
  have xd := h.narrow hi e
  exact ⟨xd.trans (A.below (A.symm e)),
    fun t n z hz => (A.valid hz.1 e x xd).mpr (h.2 t n z hz)⟩

theorem Fits.transport (h : A.Fits S i x) (hi : S ≤ A.facet i) (hj : S ≤ A.facet j)
    {z : X.V → D} (hz : X.sat z) (xz : x ≤ z i) : A.Fits S j x ∧ x ≤ z j := by
  let F : S.val → Set X.V := fun t => t.val.val
  have sub : ∀ {k}, Shared F k → S ≤ A.facet k := fun {_} s ⦃t⦄ ht => s ⟨t,ht⟩
  refine (A.conn F (fun t => t.val.property.1) (fun k => A.Fits S k x ∧ x ≤ z k) ?_
    i j (fun t => hi t.property) (fun t => hj t.property)).mp ⟨h,xz⟩
  intro a b q e ha hb
  exact ⟨fun ⟨f,l⟩ => ⟨f.move (sub hb) (A.symm e),
    (A.valid hz e x (f.narrow (sub hb) (A.symm e))).mp l⟩,
    fun ⟨f,l⟩ => ⟨f.move (sub ha) e,(A.valid hz e x (f.narrow (sub ha) e)).mpr l⟩⟩

theorem Fits.overlap (e : A.edge i j d) :
    A.Fits (A.facet i ⊓ₛ A.facet j) j d := by
  refine ⟨A.below e,?_⟩
  intro t nt z hz
  by_cases hj : j ∈ t.val
  · have ni : i ∉ t.val := fun hi => nt ⟨hi,hj⟩
    exact (A.valid hz.1 e d le_rfl).mp ((A.below (A.symm e)).trans (hz.2 i ni).ge)
  exact (A.below e).trans (hz.2 j hj).ge

variable (A)

def Formula (z : X.V → D) (f : A.T → D) : Prop :=
  ∀ S i, S ≤ A.facet i → ∀ x, x ≤ f S ↔ A.Fits S i x ∧ x ≤ z i

theorem formula_exists [Cpo D] (small : ∀ v, (Iic (X.w v)).Finite) {z : X.V → D} (hz : X.sat z) :
    ∃ f, A.Formula z f := by
  have localInf : ∀ S : A.T, ∃ d, ∀ i, S ≤ A.facet i → ∀ x, x ≤ d ↔ A.Fits S i x ∧ x ≤ z i := by
    intro S
    obtain ⟨v,hv⟩ := A.inside S
    let M := {y | y = z v ∨ (∃ t : A.Token, t ∉ S.val ∧ ∃ s, Supported X t.val s ∧ y = s v)}
    have sub : M ⊆ Iic (X.w v) := by
      rintro _ (rfl|⟨_,_,s,hs,rfl⟩)
      · exact A.bound hz v
      · exact A.bound hs.1 v
    obtain ⟨d,hd⟩ := bounded_inf (small v) M sub
    refine ⟨d,?_⟩
    intro i hi x
    rw [hd]
    constructor
    · rintro ⟨xw,h⟩
      have fx : A.Fits S v x := ⟨xw,fun t n s hs => h _ (Or.inr ⟨t,n,s,hs,rfl⟩)⟩
      exact fx.transport hv hi hz (h _ (Or.inl rfl))
    rintro ⟨fx,xz⟩
    obtain ⟨fv,l⟩ := fx.transport hi hv hz xz
    refine ⟨fv.1,?_⟩
    rintro _ (rfl|⟨t,n,s,hs,rfl⟩)
    · exact l
    · exact fv.2 t n s hs
  choose f hf using localInf
  exact ⟨f,hf⟩

end Atlas
end StableBifiniteness

end

/-! ## StableBifiniteness.Product -/
noncomputable section
/-! The cartesian structure of meet-cpos with conditionally multiplicative maps. -/
universe u v w r
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} {Z : Type w} {V : Type r}
    [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [PartialOrder V]

theorem fst_mono : Monotone (Prod.fst : X × Y → X) := fun _ _ h => h.1
theorem snd_mono : Monotone (Prod.snd : X × Y → Y) := fun _ _ h => h.2

theorem prod_fst {s : Set (X × Y)} {a : X × Y} (h : IsLUB s a) :
    IsLUB (Prod.fst '' s) a.1 := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.1 hx).1
  intro b hb
  exact (h.2 (show (b,a.2) ∈ upperBounds s from
    fun {x} hx => ⟨hb ⟨x,hx,rfl⟩,(h.1 hx).2⟩)).1

theorem prod_snd {s : Set (X × Y)} {a : X × Y} (h : IsLUB s a) :
    IsLUB (Prod.snd '' s) a.2 := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.1 hx).2
  intro b hb
  exact (h.2 (show (a.1,b) ∈ upperBounds s from
    fun {x} hx => ⟨(h.1 hx).1,hb ⟨x,hx,rfl⟩⟩)).2

variable [Cpo X] [Cpo Y] [Cpo Z] [Cpo V]

instance prodCpo : Cpo (X × Y) where
  m := ⟨fun x y => (x.1 ⊓ₛ y.1,x.2 ⊓ₛ y.2), by
    intro x a b w aw bw
    constructor
    · intro h
      obtain ⟨l,r⟩ := (Cpo.m.le_cap aw.1 bw.1).mp h.1
      obtain ⟨l',r'⟩ := (Cpo.m.le_cap aw.2 bw.2).mp h.2
      exact ⟨⟨l,l'⟩,⟨r,r'⟩⟩
    rintro ⟨l,r⟩
    exact ⟨Cpo.m.lb aw.1 bw.1 l.1 r.1,Cpo.m.lb aw.2 bw.2 l.2 r.2⟩⟩
  zero := (Cpo.zero,Cpo.zero)
  bot := fun _ => ⟨Cpo.bot _,Cpo.bot _⟩
  complete := by
    intro s hs
    obtain ⟨x,hx⟩ := Cpo.complete (hs.image fst_mono)
    obtain ⟨y,hy⟩ := Cpo.complete (hs.image snd_mono)
    refine ⟨(x,y),fun {a} ha => ⟨hx.1 ⟨a,ha,rfl⟩,hy.1 ⟨a,ha,rfl⟩⟩,?_⟩
    intro a ha
    exact ⟨hx.2 (by rintro _ ⟨v,hv,rfl⟩; exact (ha hv).1),
      hy.2 (by rintro _ ⟨v,hv,rfl⟩;exact (ha hv).2)⟩
  continuous := by
    intro s x y w t hs hx xw yw h
    exact ⟨Cpo.continuous (hs.image fst_mono) (prod_fst hx) xw.1 yw.1
      (by rintro _ ⟨v,hv,rfl⟩;exact (h v hv).1),
      Cpo.continuous (hs.image snd_mono) (prod_snd hx) xw.2 yw.2
      (by rintro _ ⟨v,hv,rfl⟩;exact (h v hv).2)⟩

namespace Hom

def fst : X × Y ⇒ₛ X where
  val := Prod.fst
  mono := fst_mono
  cont := fun _ _ _ _ hx h => (prod_fst hx).2
    (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)
  stable := fun _ _ _ _ l r => Cpo.m.lb l.1 r.1

def snd : X × Y ⇒ₛ Y where
  val := Prod.snd
  mono := snd_mono
  cont := fun _ _ _ _ hx h => (prod_snd hx).2
    (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)
  stable := fun _ _ _ _ l r => Cpo.m.lb l.2 r.2

def pair (f : X ⇒ₛ Y) (g : X ⇒ₛ Z) : X ⇒ₛ Y × Z where
  val := fun x => (f x,g x)
  mono := fun _ _ h => ⟨f.mono h,g.mono h⟩
  cont := fun _ _ _ hs hx h => ⟨f.cont hs hx (fun v hv => (h v hv).1),
    g.cont hs hx (fun v hv => (h v hv).2)⟩
  stable := fun _ _ _ _ l r a b => ⟨f.stable l r a.1 b.1,g.stable l r a.2 b.2⟩

def eval : (X ⇒ₛ Y) × X ⇒ₛ Y where
  val := fun x => x.1 x.2
  mono := fun x y h => (h.1.1 _).trans (y.1.mono h.2)
  cont := by
    intro s x b hs hx h
    refine x.1.cont (hs.image snd_mono) (prod_snd hx) ?_
    rintro _ ⟨u,hu,rfl⟩
    apply (point (hs.image fst_mono) (prod_fst hx) u.2).2
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨z,hz,uz,vz⟩ := hs.up hu hv
    exact ((vz.1.1 _).trans (z.1.mono uz.2)).trans (h z hz)
  stable := by
    intro a b w t aw bw ta tb
    have l := a.1.mono (show a.2 ≤ w.2 from aw.2)
    have r := b.1.mono (show b.2 ≤ w.2 from bw.2)
    have h := w.1.stable aw.2 bw.2 (ta.trans (aw.1.1 _)) (tb.trans (bw.1.1 _))
    have mw := (Cpo.m.l aw.2 bw.2).trans aw.2
    change t ≤ (a.1 ⊓ₛ b.1) (a.2 ⊓ₛ b.2)
    rw [meet_app aw.1 bw.1]
    exact Cpo.m.lb (aw.1.1 _) (bw.1.1 _) (aw.1.2 mw (ta.trans l) h)
      (bw.1.2 mw (tb.trans r) h)

def curry (f : X × Y ⇒ₛ Z) : X ⇒ₛ Y ⇒ₛ Z := by
  let F := fun x : X => f.comp ((const Y x).pair (ident Y))
  let G := fun y : Y => f.comp ((ident X).pair (const X y))
  refine family F ?_ G (fun _ _ => rfl)
  intro x y xy
  refine ⟨fun z => f.mono (show (x,z) ≤ (y,z) from ⟨xy,le_rfl⟩),?_⟩
  intro u v a uv l r
  have h := f.stable (show (x,v) ≤ (y,v) from ⟨xy,le_rfl⟩)
    (show (y,u) ≤ (y,v) from ⟨le_rfl,uv⟩) l r
  change a ≤ f (x ⊓ₛ y,v ⊓ₛ u) at h
  rw [Cpo.m.cap_left xy,Cpo.m.cap_right uv] at h
  exact h

def uncurry (f : X ⇒ₛ Y ⇒ₛ Z) : X × Y ⇒ₛ Z :=
  eval.comp ((f.comp fst).pair snd)

@[simp] theorem curry_app (f : X × Y ⇒ₛ Z) (x : X) (y : Y) : curry f x y = f (x,y) := rfl
@[simp] theorem uncurry_app (f : X ⇒ₛ Y ⇒ₛ Z) (x : X) (y : Y) :
    uncurry f (x,y) = f x y := rfl

def currying : (X × Y ⇒ₛ Z) ⇒ₛ X ⇒ₛ Y ⇒ₛ Z := by
  refine family curry ?_ (fun x => pre ((const Y x).pair (ident Y))) (fun _ _ => rfl)
  intro f g fg
  refine ⟨fun x => pre_mono ((const Y x).pair (ident Y)) fg,?_⟩
  intro x y t xy ty tx
  apply below tx (show curry f x ≤ curry g x from pre_mono ((const Y x).pair (ident Y)) fg)
  intro z
  exact fg.2 (show (x,z) ≤ (y,z) from ⟨xy,le_rfl⟩) (ty.1 z) (tx.1 z)

def uncurrying : (X ⇒ₛ Y ⇒ₛ Z) ⇒ₛ X × Y ⇒ₛ Z := by
  refine family uncurry ?_
    (fun x => (applyAt x.2).comp (applyAt x.1)) (fun _ _ => rfl)
  intro f g fg
  refine ⟨fun x => (fg.1 x.1).1 x.2,?_⟩
  intro a b z ab zb za
  have h : f b.1 ⊓ₛ g a.1 = f a.1 := (restrict fg ab.1).symm
  have ma := (fg.1 b.1).2 ab.2 zb (za.trans ((g.mono ab.1).1 _))
  have k := Cpo.m.lb ((fg.1 b.1).1 a.2) ((g.mono ab.1).1 a.2) ma za
  rw [← meet_app (fg.1 b.1) (g.mono ab.1) a.2, h] at k
  exact k

end Hom

def curryRetract : Retract (X ⇒ₛ Y ⇒ₛ Z) (X × Y ⇒ₛ Z) :=
  ⟨Hom.uncurrying,Hom.currying,fun _ => Hom.ext fun _ => Hom.ext fun _ => rfl⟩

def Retract.prod (p : Retract X Y) (q : Retract Z V) : Retract (X × Z) (Y × V) where
  i := (p.i.comp Hom.fst).pair (q.i.comp Hom.snd)
  r := (p.r.comp Hom.fst).pair (q.r.comp Hom.snd)
  ri := by
    rintro ⟨x,z⟩
    exact Prod.ext (p.ri x) (q.ri z)

end StableBifiniteness

end

/-! ## StableBifiniteness.Probes -/
noncomputable section
universe u
namespace StableBifiniteness
open Set
variable {D : Type u}

variable [PartialOrder D] [Cpo D] {B : Set D}

structure Separate {I : Type} (f : I → D) : Prop where
  small : ∀ i, Compact (f i)
  apart : ∀ i j, Compatible (f i) (f j) → i = j

end StableBifiniteness

end

/-! ## StableBifiniteness.Selectors -/
noncomputable section
/-! Multiplexing arbitrary stable maps at incompatible compact probes. -/
open Classical
universe u v w
namespace StableBifiniteness
open Set

namespace Separate
variable {I : Type}
    {X : Type u} {Y : Type v} {Z : Type w} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    [Cpo X] [Cpo Y] [Cpo Z] {t : I → X} (sep : Separate t) {i : I} {x y : X}

def route (t : I → X) (u : I → Y) (x : X) :=
  if h : ∃ i, t i ≤ x then u h.choose else Cpo.zero

omit [Cpo X] in
theorem found (sep : Separate t) (u : I → Y) (h : t i ≤ x) :
    route t u x = u i := by
  have e : ∃ i, t i ≤ x := ⟨i,h⟩
  unfold route
  rw [dite_eq_left e,sep.apart _ _ ⟨x,e.choose_spec,h⟩]

omit [Cpo X] in
theorem absent (u : I → Y) (h : ¬ ∃ i, t i ≤ x) :
    route t u x = Cpo.zero := dite_eq_right h

omit [Cpo X] in
theorem trace (sep : Separate t) (u : I → Y) {z : Y} (h : z ≤ route t u x)
    (n : ¬ z ≤ Cpo.zero) : ∃ i, t i ≤ x ∧ z ≤ u i := by
  by_cases e : ∃ i, t i ≤ x
  · obtain ⟨i,hi⟩ := e
    exact ⟨i,hi,h.trans (sep.found u hi).le⟩
  exact (n (h.trans (absent u e).le)).elim

def select (sep : Separate t) (u : I → Y) : X ⇒ₛ Y where
  val := route t u
  mono := by
    intro a b l
    by_cases e : ∃ i, t i ≤ a
    · obtain ⟨i,h⟩ := e
      rw [sep.found u h,sep.found u (h.trans l)]
    rw [absent u e]
    exact Cpo.bot _
  cont := by
    intro s v q hs l h
    by_cases e : ∃ i, t i ≤ v
    · obtain ⟨i,hi⟩ := e
      obtain ⟨a,ha,g⟩ := sep.small i hs l hi
      exact (sep.found u hi).le.trans ((sep.found u g).ge.trans (h a ha))
    rw [absent u e]
    exact Cpo.bot _
  stable := by
    intro a b r z l k za zb
    by_cases e : z ≤ Cpo.zero
    · exact e.trans (Cpo.bot _)
    obtain ⟨i,hi,p⟩ := sep.trace u za e
    obtain ⟨j,hj,_⟩ := sep.trace u zb e
    have ij := sep.apart i j ⟨r,hi.trans l,hj.trans k⟩
    subst j
    exact p.trans (sep.found _ (Cpo.m.lb l k hi hj)).ge

theorem mono (sep : Separate t) {u v : I → Y} (h : u ≤ v) :
    sep.select u ≤ sep.select v := by
  constructor
  · intro a
    by_cases e : ∃ i, t i ≤ a
    · obtain ⟨i,hi⟩ := e
      exact (sep.found u hi).le.trans ((h i).trans (sep.found v hi).ge)
    exact (absent u e).le.trans (Cpo.bot _)
  intro a b z l zb za
  by_cases e : z ≤ Cpo.zero
  · exact e.trans (Cpo.bot _)
  obtain ⟨i,hi,_⟩ := sep.trace v za e
  exact (zb.trans (sep.found u (hi.trans l)).le).trans (sep.found u hi).ge

def collect (sep : Separate t) (f : I → Z ⇒ₛ Y) : Z ⇒ₛ X ⇒ₛ Y := by
  let g := fun z => sep.select (fun i => f i z)
  let ev := fun x => if e : ∃ i, t i ≤ x then f e.choose else Hom.const Z Cpo.zero
  refine Hom.family g (fun _ _ l => sep.mono (fun i => (f i).mono l)) ev ?_
  intro z x
  change route t (fun i => f i z) x = ev x z
  unfold route ev
  split <;> rfl

theorem recover (sep : Separate t) (f : I → Z ⇒ₛ Y) (z : Z) (i : I) :
    sep.collect f z (t i) = f i z := sep.found (fun i => f i z) le_rfl

end Separate
end StableBifiniteness

end

/-! ## StableBifiniteness.Coding -/
noncomputable section
/-! Coding finite coherence spaces by a pair of conflicting compacts. -/
open Classical
universe u v
namespace StableBifiniteness.Faces
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {I : Type} [Finite I]
    {R : I → I → Prop} {i j : I} {a b : D}

def code (a b : D) (i j : I) (s : Faces R) :=
  if i ∈ s.val then a else if ¬ R i j ∧ j ∈ s.val then b else Cpo.zero

omit [Finite I] in
theorem pos (a b : D) (j : I) {s : Faces R} (h : i ∈ s.val) : code a b i j s = a :=
  ite_eq_left h

omit [Finite I] in
theorem neg (a b : D) {s : Faces R} (n : ¬ R i j) (h : j ∈ s.val) :
    code a b i j s = b := by
  have nh : i ∉ s.val := fun hi => n (s.property i hi j h)
  unfold code
  rw [ite_eq_right nh,ite_eq_left ⟨n,h⟩]

omit [Finite I] in
theorem read_code {s : Faces R} {z : D} (h : z ≤ code a b i j s) (nz : ¬ z ≤ Cpo.zero) :
    (i ∈ s.val ∧ z ≤ a) ∨ (¬ R i j ∧ j ∈ s.val ∧ z ≤ b) := by
  unfold code at h
  split at h
  · exact Or.inl ⟨by assumption,h⟩
  split at h
  · rename_i ok
    exact Or.inr ⟨ok.1,ok.2,h⟩
  exact (nz h).elim

def encode (R : I → I → Prop) (a b : D) (i j : I) : Faces R ⇒ₛ D := by
  refine finiteHom (code a b i j) ?_ ?_
  · intro s t st
    by_cases e : code a b i j s ≤ Cpo.zero
    · exact e.trans (Cpo.bot _)
    rcases read_code le_rfl e with ⟨hs,l⟩|⟨n,hs,l⟩
    · exact l.trans (pos a b j (s := t) (st hs)).ge
    exact l.trans (neg a b (s := t) n (st hs)).ge
  intro s t w z sw tw zs zt
  by_cases e : z ≤ Cpo.zero
  · exact e.trans (Cpo.bot _)
  rcases read_code zs e with ⟨hs,l⟩|⟨n,hs,l⟩ <;>
    rcases read_code zt e with ⟨ht,_⟩|⟨m,ht,_⟩
  · exact l.trans (pos (i := i) a b j (s := s ⊓ₛ t) (And.intro hs ht)).ge
  · exact (m (w.property i (sw hs) j (tw ht))).elim
  · exact (n (w.property i (tw ht) j (sw hs))).elim
  · exact l.trans (neg a b (s := s ⊓ₛ t) n (And.intro hs ht)).ge

variable {X : Type v} [PartialOrder X] [Cpo X] (q : I → I → X ⇒ₛ D)

def Accepts (R : I → I → Prop) (a b : D) (q : I → I → X ⇒ₛ D) (x : X) (i : I) :=
  a ≤ q i i x ∧ ∀ j, ¬ R i j → a ≤ q i j x ∧ b ≤ q j i x

omit [Finite I] in
theorem accepts_mono {x y : X} (xy : x ≤ y) (h : Accepts R a b q x i) :
    Accepts R a b q y i :=
  ⟨h.1.trans ((q _ _).mono xy),fun j n =>
    ⟨(h.2 j n).1.trans ((q _ _).mono xy),(h.2 j n).2.trans ((q _ _).mono xy)⟩⟩

theorem accepts_at {s : Set X} {x : X} (ha : Compact a) (hb : Compact b)
    (hs : Asc s) (l : IsLUB s x) (h : Accepts R a b q x i) : ∃ z ∈ s, Accepts R a b q z i := by
  have get : ∀ (f : X ⇒ₛ D) (d : D), Compact d → d ≤ f x → ∃ t ∈ s, d ≤ f t := by
    intro f d k dx
    obtain ⟨_,⟨t,ht,rfl⟩,e⟩ := k (hs.image f.mono) (f.lub hs l) dx
    exact ⟨t,ht,e⟩
  obtain ⟨u,hu,e⟩ := get _ _ ha h.1
  let J := {j | ¬ R i j}
  have each : ∀ j ∈ J, ∃ t ∈ s, a ≤ q i j t ∧ b ≤ q j i t := by
    intro j hj
    obtain ⟨v,hv,r⟩ := get _ _ ha (h.2 j hj).1
    obtain ⟨w,hw,t⟩ := get _ _ hb (h.2 j hj).2
    obtain ⟨z,hz,vz,wz⟩ := hs.up hv hw
    exact ⟨z,hz,r.trans ((q _ _).mono vz),t.trans ((q _ _).mono wz)⟩
  obtain ⟨v,hv,k⟩ := hs.choose_finite (Set.toFinite J)
    (fun j t => a ≤ q i j t ∧ b ≤ q j i t) each
    (fun _ _ _ _ _ _ xy h => ⟨h.1.trans ((q _ _).mono xy),h.2.trans ((q _ _).mono xy)⟩)
  obtain ⟨z,hz,uz,vz⟩ := hs.up hu hv
  exact ⟨z,hz,e.trans ((q _ _).mono uz),fun j n =>
    ⟨(k j n).1.trans ((q _ _).mono vz),(k j n).2.trans ((q _ _).mono vz)⟩⟩

def decode (sym : ∀ i j, R i j → R j i) (ha : Compact a) (hb : Compact b)
    (ne : ¬ Compatible a b) : X ⇒ₛ Faces R where
  val := fun x => ⟨{i | Accepts R a b q x i},by
    intro i hi j hj
    by_contra n
    exact ne ⟨q i j x,(hi.2 j n).1,(hj.2 i (fun r => n (sym _ _ r))).2⟩⟩
  mono := fun _ _ xy _ h => accepts_mono q xy h
  cont := by
    intro s x t hs l h i hi
    obtain ⟨z,hz,e⟩ := accepts_at q ha hb hs l hi
    exact h z hz e
  stable := by
    intro x y w z xw yw zx zy i hi
    have l := zx hi
    have r := zy hi
    exact ⟨(q i i).stable xw yw l.1 r.1,fun j n =>
      ⟨(q i j).stable xw yw (l.2 j n).1 (r.2 j n).1,
        (q j i).stable xw yw (l.2 j n).2 (r.2 j n).2⟩⟩

theorem recover {x : X} {s : Faces R} (sym : ∀ i j, R i j → R j i)
    (ha : Compact a) (hb : Compact b) (ne : ¬ Compatible a b)
    (eq : ∀ i j, q i j x = code a b i j s) :
    decode q sym ha hb ne x = s := by
  apply le_antisymm
  · intro i hi
    by_contra n
    have az := hi.1.trans (eq i i).le
    have l : code a b i i s = Cpo.zero := by
      unfold code
      rw [ite_eq_right n,ite_eq_right (fun h => n h.2)]
    exact ne ⟨b,(az.trans l.le).trans (Cpo.bot _),le_rfl⟩
  intro i hi
  refine ⟨(pos a b i hi).ge.trans (eq i i).ge,?_⟩
  intro j n
  rw [eq,eq]
  exact ⟨(pos a b j hi).ge,(neg a b (fun e => n (sym _ _ e)) hi).ge⟩

end StableBifiniteness.Faces

end

/-! ## StableBifiniteness.Sparse -/
noncomputable section
/-!
The closed subset lemma, simultaneously for every relative bottom.
The stable retraction onto the upper cone is used as an endomap to
avoid any assumption about preservation of algebraicity by retracts.
-/
universe u
namespace StableBifiniteness
open Set
variable {X : Type u} [PartialOrder X] [Cpo X] {B A : Set X} {c : X}

open Classical in
def clip (k : Compact c) : End X where
  val := fun x => if c ≤ x then x else c
  mono := by
    intro x y xy
    dsimp only
    by_cases h : c ≤ x
    · rw [ite_eq_left h,ite_eq_left (h.trans xy)]
      exact xy
    rw [ite_eq_right h]
    split
    · assumption
    · exact le_rfl
  cont := by
    intro s x b hs hx h
    by_cases e : c ≤ x
    · rw [ite_eq_left e]
      obtain ⟨v,hv,cv⟩ := k hs hx e
      apply hx.2
      intro a ha
      obtain ⟨w,hw,aw,vw⟩ := hs.up ha hv
      have l := h w hw
      rw [ite_eq_left (cv.trans vw)] at l
      exact aw.trans l
    rw [ite_eq_right e]
    obtain ⟨v,hv⟩ := hs.ne
    have l := h v hv
    rw [ite_eq_right (fun cv => e (cv.trans (hx.1 hv)))] at l
    exact l
  stable := by
    intro x y w z xw yw zx zy
    by_cases hx : c ≤ x
    · by_cases hy : c ≤ y
      · rw [ite_eq_left hx] at zx
        rw [ite_eq_left hy] at zy
        rw [ite_eq_left (Cpo.m.lb xw yw hx hy)]
        exact Cpo.m.lb xw yw zx zy
      rw [ite_eq_right hy] at zy
      rw [ite_eq_right (fun a => hy (a.trans (Cpo.m.r xw yw)))]
      exact zy
    rw [ite_eq_right hx] at zx
    rw [ite_eq_right (fun a => hx (a.trans (Cpo.m.l xw yw)))]
    exact zx

theorem clip_fix (k : Compact c) {x : X} (h : c ≤ x) : clip k x = x := by
  simp only [clip,ite_eq_left h]

theorem clip_lower (k : Compact c) (x : X) : c ≤ clip k x := by
  simp only [clip]
  split
  · assumption
  · exact le_rfl

/-- The map supplied by a relative closed set. Compact membership is
recovered exactly from its fixed points. -/
theorem realize_closed (good : Good X) (cl : Closed c A) (sub : ∀ a ∈ A, Compact a)
    (k : Compact c) :
    ∃ f : End X, f ≤ clip k ∧ (∀ P : End X, (∀ a ∈ A, P a = a) → ∀ x, f x ≤ P (clip k x)) ∧ (∀ a ∈ A, f a = a) ∧
        (∀ a, Compact a → f a = a → a ∈ A) := by
  let R := clip k
  let S := fun x => A ∩ Iic (R x)
  have ds : ∀ x, Asc (S x) := by
    intro x
    refine ⟨⟨c,cl.base,clip_lower k x⟩,?_⟩
    rintro a b ⟨ha,ax⟩ ⟨hb,bx⟩
    obtain ⟨z,m,hz⟩ := (good.mub (sub a ha) (sub b hb)).2 (R x) ax bx
    exact ⟨z,⟨cl.join ha hb m,hz⟩,m.left,m.right⟩
  choose u hu using fun x => Cpo.complete (ds x)
  have ub : ∀ x, u x ≤ R x := fun x => (hu x).2 (fun {_} h => h.2)
  have mono : Monotone u := by
    intro x y h
    exact (hu x).2 (fun {_} hx => (hu y).1 ⟨hx.1,le_trans hx.2 (R.mono h)⟩)
  have low : ∀ ⦃x y z⦄, x ≤ y → z ≤ u y → z ≤ R x → z ≤ u x := by
    intro x y z xy zy zx
    refine (Cpo.m.lb (R.mono xy) (ub y) zx zy).trans ?_
    apply Cpo.continuous (ds y) (hu y) (ub y) (R.mono xy)
    intro a ha
    have ax : a ≤ R y := ha.2
    have l := Cpo.m.l (R.mono xy) ax
    have r := Cpo.m.r (R.mono xy) ax
    have c0 := Cpo.m.lb (R.mono xy) ax (clip_lower k x) (cl.above ha.1)
    exact (hu x).1 ⟨cl.down ha.1 c0 r,l⟩
  let f : End X :=
    { val := u
      mono := mono
      cont := by
        intro t x b ht hx h
        apply (hu x).2
        intro a ha
        obtain ⟨_,⟨v,hv,rfl⟩,av⟩ :=
          sub a ha.1 (ht.image R.mono) (R.lub ht hx) ha.2
        exact ((hu v).1 ⟨ha.1,av⟩).trans (h v hv)
      stable := by
        intro x y w z xw yw zx zy
        exact low ((Cpo.m.l xw yw).trans xw) (zx.trans (mono xw))
          (R.stable xw yw (zx.trans (ub x)) (zy.trans (ub y))) }
  refine ⟨f,⟨ub,low⟩,?_,?_,?_⟩
  · intro P hp x
    exact (hu x).2 (fun {a} ha => (hp a ha.1).ge.trans (P.mono ha.2))
  · intro a ha
    have e : R a = a := clip_fix k (cl.above ha)
    exact le_antisymm ((ub a).trans e.le) ((hu a).1 ⟨ha,e.ge⟩)
  intro a ha he
  obtain ⟨v,hv,av⟩ := ha (ds a) (hu a) he.ge
  have va := ((hu a).1 hv).trans he.le
  exact le_antisymm va av ▸ hv.1

theorem sparse (good : Good X) (approx : ApproxAt X) : Sparse good.basis := by
  intro c B cl sub gen
  have mem : ∀ x ∈ B, Compact x := fun _ h => sub h
  have k := mem _ cl.base
  obtain ⟨S,fs,sb,hS⟩ := gen
  have ss : insert c S ⊆ B := Set.insert_subset cl.base sb
  obtain ⟨P,hp,fp,fixed⟩ := approx (clip k) (insert c S) (fs.insert _)
    (fun a ha => mem a (ss ha)) (fun _ ha => clip_fix k (cl.above (ss ha)))
  have fix : ∀ a ∈ S, P a = a := fun a ha => fixed a (Set.mem_insert_of_mem c ha)
  -- When the seed set is empty the bottom must still be fixed.
  let R := {x | c ≤ x ∧ P x = x}
  have above : ∀ a, c ≤ a → P a ≤ a :=
    fun _ e => (hp.1 _).trans (clip_fix k e).le
  have all : ∀ a ∈ B, P a = a := by
    have closedR : Closed c R := by
      refine ⟨⟨le_rfl,?_⟩,fun _ h => h.1,?_,?_⟩
      · exact fixed c (Set.mem_insert _ _)
      · intro x y hy cx xy
        exact ⟨cx,le_antisymm (above _ cx) (hp.2 xy (xy.trans hy.2.ge) (clip_fix k cx).ge)⟩
      intro x y w hx hy m
      have cw := hx.1.trans m.left
      exact ⟨cw,le_antisymm (above _ cw) (m.least (hx.2.ge.trans (P.mono m.left))
        (hy.2.ge.trans (P.mono m.right)) (above _ cw))⟩
    exact fun _ h => (hS R closedR (fun a ha => ⟨cl.above (sb ha), fix a ha⟩) h).2
  let recover := fun f : End X => {a | Compact a ∧ f a = a}
  apply (fp.image recover).subset
  intro A ha
  obtain ⟨f,le,ub,fa,af⟩ := realize_closed good ha.1 (fun _ h => mem _ (ha.2 h)) k
  have flo : ∀ x, f x ≤ P x := by
    intro x
    have a := ub P (fun a h => all a (ha.2 h)) x
    by_cases cx : c ≤ x
    · rwa [clip_fix k cx] at a
    have ex : clip k x = c := by simp only [clip,ite_eq_right cx]
    have e : c ≤ P x := by
      have h : c ≤ P c := (all c cl.base).ge
      exact (hp.2 (Cpo.bot c) h (clip_lower k _)).trans (P.mono (Cpo.bot x))
    exact ((le.1 x).trans ex.le).trans e
  refine ⟨f,Hom.below le hp flo,?_⟩
  exact Set.ext fun x => ⟨fun h => af x h.1 h.2, fun h => ⟨mem _ (ha.2 h),fa _ h⟩⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Box -/
noncomputable section
/-! The interval object and the order inside its principal ideals (Lemma 3.3). -/
universe u
namespace StableBifiniteness
open Set

abbrev Box (X : Type u) [PartialOrder X] [Cpo X] := Bool ⇒ₛ X

variable {X : Type u} [PartialOrder X] [Cpo X] {a b c d w : X} {f g h : Box X}

def box (l : a ≤ b) : Box X := threshold (compact_finite true) l

@[simp] theorem box_lo (l : a ≤ b) : box l false = a :=
  low _ _ (show ¬ true ≤ false by decide)

@[simp] theorem box_hi (l : a ≤ b) : box l true = b := high _ _ le_rfl

theorem box_order : f false ≤ f true := f.mono (by decide)

theorem box_ext (e : f false = g false) (e' : f true = g true) : f = g := by
  apply Hom.ext
  rintro (_|_)
  · exact e
  · exact e'

theorem box_le : f ≤ g ↔ f true ≤ g true ∧ f false = f true ⊓ₛ g false := by
  refine ⟨fun e => ⟨e.1 _,Hom.restrict e (by decide)⟩,?_⟩
  rintro ⟨l,eq⟩
  refine ⟨?_,?_⟩
  · rintro (_|_)
    · exact eq.le.trans (Cpo.m.r l box_order)
    · exact l
  · rintro (_|_) (_|_) z e h k
    · exact h
    · exact (Cpo.m.lb l box_order h k).trans eq.ge
    · exact absurd e (by decide)
    · exact h

theorem const_box_le : Hom.const Bool c ≤ f ↔ c ≤ f false := by
  refine ⟨fun h => h.1 _,fun h => Hom.const_le ?_⟩
  rintro (_|_)
  · exact h
  · exact h.trans box_order

theorem box_inside (fh : f ≤ h) (gh : g ≤ h) (le : f true ≤ g true) : f ≤ g := by
  apply Hom.below fh gh
  rintro (_|_)
  · rw [(box_le.mp fh).2,(box_le.mp gh).2]
    exact Cpo.m.mono (gh.1 _) box_order le le_rfl
  · exact le

theorem box_cut (h : Box X) (l : a ≤ h true) : ∃ f ≤ h, f true = a := by
  let f := box (Cpo.m.l l box_order)
  have e : f true = a := box_hi _
  refine ⟨f,box_le.mpr ⟨e.le.trans l,?_⟩,e⟩
  rw [e]
  exact box_lo _

theorem box_mub_of (fh : f ≤ h) (gh : g ≤ h) (m : Mub (f true) (g true) (h true)) :
    Mub f g h := by
  refine ⟨fh,gh,?_⟩
  intro k fk gk kh
  exact box_inside le_rfl kh (m.least (fk.1 true) (gk.1 true) (kh.1 true))

theorem box_mub (m : Mub f g h) : Mub (f true) (g true) (h true) := by
  refine ⟨m.left.1 _,m.right.1 _,?_⟩
  intro a fa ga ah
  obtain ⟨r,rh,e⟩ := box_cut h ah
  have hr := m.least (box_inside m.left rh (fa.trans e.ge))
    (box_inside m.right rh (ga.trans e.ge)) rh
  exact (hr.1 true).trans e.le

private def family (h : Box X) := {f | f ≤ h ∧ Compact (f true)}

private theorem box_family (alg : Algebraic X) (h : Box X) :
    Asc (family h) ∧ IsLUB (family h) h := by
  have lift : ∀ a ∈ Appr (h true), ∃ f ∈ family h, f true = a := by
    intro a ha
    obtain ⟨f,fh,e⟩ := box_cut h ha.2
    exact ⟨f,⟨fh,e.symm ▸ ha.1⟩,e⟩
  have dir : Asc (family h) := by
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha⟩ := (alg (h true)).1.ne
      obtain ⟨f,hf,_⟩ := lift a ha
      exact ⟨f,hf⟩
    rintro f g ⟨fh,fc⟩ ⟨gh,gc⟩
    obtain ⟨a,ha,fa,ga⟩ := (alg (h true)).1.up
      (show f true ∈ Appr (h true) from ⟨fc,fh.1 true⟩)
      (show g true ∈ Appr (h true) from ⟨gc,gh.1 true⟩)
    obtain ⟨k,hk,e⟩ := lift a ha
    exact ⟨k,hk,box_inside fh hk.1 (fa.trans e.ge),box_inside gh hk.1 (ga.trans e.ge)⟩
  obtain ⟨s,hs⟩ := Cpo.complete dir
  have sh : s ≤ h := hs.2 (fun {_} e => e.1)
  have hs' : h true ≤ s true := by
    apply (alg (h true)).2.2
    intro a ha
    obtain ⟨f,hf,e⟩ := lift a ha
    exact e.ge.trans ((hs.1 hf).1 true)
  exact ⟨dir,(le_antisymm sh (box_inside le_rfl sh hs')) ▸ hs⟩

theorem compact_box (alg : Algebraic X) (hf : Compact f) : Compact (f true) :=
  ((compact_iff_hit.mp hf) (box_family alg f).1 (box_family alg f).2).2

theorem compact_of_top (cf : Compact (f true)) : Compact f :=
  compact_test (Set.finite_singleton true)
    (by rintro _ rfl; exact cf) fun _ g e => box_inside le_rfl g (e true rfl)

theorem box_good (good : Good X) : Good (Box X) := by
  constructor
  · intro h
    have eq : Appr h = family h :=
      Set.ext fun _ => ⟨fun g => ⟨g.2,compact_box good.alg g.1⟩,
        fun g => ⟨compact_of_top g.2,g.1⟩⟩
    rw [eq]
    exact box_family good.alg _
  · intro f g hf hg
    have cf := compact_box good.alg hf
    have cg := compact_box good.alg hg
    obtain ⟨fm,upper⟩ := good.mub cf cg
    constructor
    · let S := {h : Box X | Mub f g h}
      let E := fun h : Box X => (h false,h true)
      have inj : Set.InjOn E S := by
        intro u _ v _ eq
        exact box_ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      apply Set.Finite.of_finite_image (f := E) _ inj
      apply (fm.biUnion (t := fun a => (fun t => (t,a)) '' Iic a)
        (fun _ m => (good.fin _ (compact_mub good.alg cf cg m)).image _)).subset
      rintro _ ⟨k,hk,rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨k true,box_mub hk,k false,box_order,rfl⟩
    intro h fh gh
    obtain ⟨u,m,uh⟩ := upper (h true) (fh.1 true) (gh.1 true)
    obtain ⟨k,kh,e⟩ := box_cut h uh
    rw [← e] at m
    exact ⟨k,box_mub_of (box_inside fh kh m.left) (box_inside gh kh m.right) m,kh⟩
  · intro f hf
    have inj : Set.InjOn (fun h : Box X => h true) (Iic f) :=
      fun _ l _ r eq => le_antisymm (box_inside l r eq.le) (box_inside r l eq.ge)
    apply Set.Finite.of_finite_image (f := fun h : Box X => h true) _ inj
    apply (good.fin _ (compact_box good.alg hf)).subset
    rintro _ ⟨k,hk,rfl⟩
    exact (show k ≤ f from hk).1 true

end StableBifiniteness

end

/-! ## StableBifiniteness.Loop -/
section
/-! An implication cycle with a strict cut yields two low sections. -/
universe u
namespace StableBifiniteness
variable {D : Type u} [PartialOrder D] {m : Meets D} {c : D} {B : Set D}
  {X Y : Diagram D} {p q : D × D}

/-- Concatenation of directed implications with full matching terminals. -/
theorem forces_glue {a k : X.V} {l z : Y.V} {g : X.V → D} {h : Y.V → D}
    {u v w : D} (ty : Tree m c B Y) (hw : v ≤ Y.w l) (ak : Forces X g a u k v) (lz : Forces Y h l v z w) :
    Forces (glue m X Y k l v) (Sum.elim g h) (.inl a) u (.inr z) w := by
  intro s hs gs ha
  have vk := ak (fun i => s (.inl i)) hs.1 (fun i => gs (.inl i)) ha
  have vl : v ≤ s (.inr l) := by
    have eq : m.cap (s (.inl k)) v = m.cap (s (.inr l)) v := hs.2.2
    rw [m.cap_right vk] at eq
    have sl := ty.bound (show Y.sat (fun i => s (.inr i)) from hs.2.1) l
    exact eq.le.trans (m.l sl hw)
  exact lz (fun i => s (.inr i)) hs.2.1 (fun i => gs (.inr i)) vl

def Split (m : Meets D) (c : D) (B : Set D) (p : D × D) : Prop :=
  ∃ (X : Diagram D) (_ : Tree m c B X) (g r : X.V → D),
    LowBound X c g ∧ LowBound X c r ∧ ∃ a z,
    X.w a = p.2 ∧ X.w z = p.2 ∧ g a = p.1 ∧ g z = p.1 ∧
    Forces X g a p.2 z p.2 ∧ p.2 ≤ r a ∧ r z = p.1

theorem loop_split (hp : p ∈ Roles c B) (hq : q ∈ Roles c B)
    (hn : ¬ p.2 ≤ q.2) (fl : Flow m c B p q) (fr : Flow m c B q p) :
    Split m c B p := by
  obtain ⟨X,tx,g,bg,a,k,wa,ga,wk,gk,f⟩ := fl
  obtain ⟨Y,ty,h,bh,l,z,wl,hl,wz,hz,f'⟩ := fr
  let T := glue m X Y k l q.2
  let s : T.V := .inl a
  let v : T.V := .inr z
  let G : T.V → D := Sum.elim g h
  have tt : Tree m c B T := .link tx ty hq.2.above wk.ge wl.ge
  have eq : m.cap (g k) q.2 = m.cap (h l) q.2 := by rw [gk,hl]
  have bG : LowBound T c G := low_glue bg bh eq
  have ff : Forces T G s p.2 v p.2 := forces_glue ty wl.ge f f'
  have cut : ∃ r, LowBound T c r ∧ p.2 ≤ r s ∧ ¬ p.2 ≤ r v := by
    obtain ⟨r,hr,br⟩ := ty.spread l hq.2.above wl.ge
    have eq' : m.cap (X.w k) q.2 = m.cap (r l) q.2 := by rw [wk,hr.at_root]
    have bX : LowBound X c X.w := ⟨tx.top,fun i => (bg.2 i).trans (tx.bound bg.1 i)⟩
    exact ⟨Sum.elim X.w r,low_glue bX ⟨hr.sat,br⟩ eq',wa.ge,
      fun e => hn (le_trans e (hr.le z))⟩
  obtain ⟨r,br,ra,rz⟩ := repeat_counter (a := s) (z := v) tt wa wz hp.2 cut
  have eq' : m.cap (G v) p.2 = m.cap (G s) p.2 := by
    change m.cap (h z) p.2 = m.cap (g a) p.2
    rw [hz,ga]
  exact ⟨glue m T T v s p.2,.link tt tt hp.2.above (show p.2 ≤ T.w v from wz.ge)
    (show p.2 ≤ T.w s from wa.ge),Sum.elim G G,r,low_glue bG bG eq',br,
    .inl s,.inr v,wa,wz,ga,hz,forces_glue tt (show p.2 ≤ T.w s from wa.ge) ff ff,ra,rz⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Descent -/
section
/-!
The finite descent in Proposition 5.1. No choice of an infinite path is
needed. First minimize the represented colors, then maximize the set
of already consumed representatives of a fixed maximal color.
-/

universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] {b : Basis D}
    {B₀ B A : Set D} {c j : D}

/-- Local primality in all principal ideals whose tops lie in B. -/
def PrimeAt (B : Set D) (j : D) : Prop :=
  ∀ ⦃x y w⦄, x ∈ B → y ∈ B → Mub x y w → j ≤ w → j ≤ x ∨ j ≤ y

theorem prime_complement (h : Closed c B) (hj : c < j) (hp : PrimeAt B j) :
    Closed c (B \ Ici j) := by
  refine ⟨⟨h.base,hj.not_ge⟩,fun _ g => h.above g.1,?_,?_⟩
  · intro x y hy cx xy
    exact ⟨h.down hy.1 cx xy,fun jx => hy.2 (le_trans jx xy)⟩
  intro x y w hx hy m
  exact ⟨h.join hx.1 hy.1 m, fun jw =>
    (hp hx.1 hy.1 m jw).elim hx.2 hy.2⟩

theorem cone_closed (h : Closed c B) (hj : j ∈ B) : Closed j (B ∩ Ici j) :=
  ⟨⟨hj,le_rfl⟩,fun _ g => g.2,
    fun _ _ g e f => ⟨h.down g.1 ((h.above hj).trans e) f,e⟩,
    fun _ _ _ hx hy m => ⟨h.join hx.1 hy.1 m,le_trans hx.2 m.left⟩⟩

/-- Change the bottom after a finite complement has been removed. -/
theorem cone_generated (h : Closed c B) (sub : B ⊆ b.K) (gen : Generated c B)
    (hj : j ∈ B) (ff : (B \ Ici j).Finite) : Generated j (B ∩ Ici j) := by
  obtain ⟨S, fs, sb, gs⟩ := gen
  let F := B \ Ici j
  let T := (S ∩ Ici j) ∪ ⋃ y ∈ F, {w | Mub j y w}
  have tf : T.Finite :=
    (fs.inter_of_left _).union (ff.biUnion (fun _ hy => b.alternatives (sub hj) (sub hy.1)))
  have ub : ∀ {w}, w ∈ T → w ∈ B ∩ Ici j := by
    intro w hw
    rcases hw with hs | hs
    · exact ⟨sb hs.1,hs.2⟩
    obtain ⟨y,hy,m⟩ := Set.mem_iUnion₂.mp hs
    exact ⟨h.join hj hy.1 m,m.left⟩
  refine ⟨T,tf,fun _ hw => ub hw,?_⟩
  intro A ha ta
  let U := {x | x ∈ B ∧ (j ≤ x → x ∈ A)}
  have replace : ∀ {x w}, x ∈ U → w ∈ B → j ≤ w → x ≤ w →
      ∃ y ∈ A, x ≤ y ∧ y ≤ w := by
    intro x w hx hw jw xw
    by_cases jx : j ≤ x
    · exact ⟨x,hx.2 jx,le_rfl,xw⟩
    obtain ⟨m,hm,mw⟩ := b.local_join (sub hw) jw xw
    have mt : m ∈ T := Or.inr (Set.mem_iUnion₂.mpr ⟨x,⟨hx.1,jx⟩,hm⟩)
    exact ⟨m,ta mt,hm.right,mw⟩
  have hu : Closed c U := by
    refine ⟨⟨h.base,fun jc => (le_antisymm jc (h.above hj)) ▸ ha.base⟩,
      fun _ g => h.above g.1, ?_, ?_⟩
    · intro x y hy cx xy
      exact ⟨h.down hy.1 cx xy,fun jx => ha.down (hy.2 (jx.trans xy)) jx xy⟩
    intro x y w hx hy m
    have hw := h.join hx.1 hy.1 m
    refine ⟨hw,fun jw => ?_⟩
    obtain ⟨x',hx',xx',xw⟩ := replace hx hw jw m.left
    obtain ⟨y',hy',yy',yw⟩ := replace hy hw jw m.right
    exact ha.join hx' hy' ⟨xw,yw,fun _ l r => m.least (xx'.trans l) (yy'.trans r)⟩
  have bu : B ⊆ U := gs U hu (fun _ hs => ⟨sb hs,fun jx => ta (Or.inl ⟨hs,jx⟩)⟩)
  exact fun _ hx => (bu hx.1).2 hx.2

structure Stage (b : Basis D) (B₀ : Set D) (c : D) (B : Set D) : Prop where
  cl : Closed c B
  sub : B ⊆ b.K
  orig : B ⊆ B₀
  gen : Generated c B
  inf : B.Infinite
  minimal : ∀ {A}, Closed c A → A ⊆ B → A.Infinite → B ⊆ A

theorem get_stage (sparse : Sparse b) (cl : Closed c B)
    (sub : B ⊆ b.K) (orig : B ⊆ B₀) (gen : Generated c B) (h : B.Infinite) :
    ∃ A ⊆ B, Stage b B₀ c A := by
  let W := {A | A ∈ ClosedParts c B ∧ A.Infinite}
  have f := sparse cl sub gen
  have fw : W.Finite := f.subset fun _ x => x.1
  obtain ⟨A, ⟨⟨ca,ab⟩,ha⟩,min⟩ := fw.exists_minimal ⟨B,⟨cl,Set.Subset.refl _⟩,h⟩
  have fa : (ClosedParts c A).Finite :=
    f.subset (fun _ x => ⟨x.1,x.2.trans ab⟩)
  exact ⟨A,ab,ca,ab.trans sub,ab.trans orig,ca.generated_of_finite_parts fa,ha,
    fun {_} cg ga hg => min ⟨⟨cg,ga.trans ab⟩,hg⟩ ga⟩

theorem Stage.next (h : Stage b B₀ c B) (sparse : Sparse b)
    (hj : j ∈ B) (cj : c < j) (hp : PrimeAt B j) :
    ∃ A ⊆ B, Stage b B₀ j A := by
  have ff : (B \ Ici j).Finite := by
    by_contra hn
    have all := h.minimal (prime_complement h.cl cj hp) Set.sdiff_subset hn
    exact (all hj).2 le_rfl
  have inf : (B ∩ Ici j).Infinite :=
    (h.inf.sdiff ff).mono fun _ hx =>
      ⟨hx.1,Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩⟩
  obtain ⟨A,ab,ha⟩ := get_stage sparse (cone_closed h.cl hj)
    (Set.inter_subset_left.trans h.sub) (Set.inter_subset_left.trans h.orig)
    (cone_generated h.cl h.sub h.gen hj ff) inf
  exact ⟨A,ab.trans Set.inter_subset_left,ha⟩

def Represented (b : Basis D) (B₀ : Set D) (c : D) (B : Set D) :=
  ClassSet b.toMeets b.zero B₀ '' Roles c B

def Reps (b : Basis D) (B₀ : Set D) (c : D) (B : Set D) (L : Set (D × D)) :=
  {p | p ∈ Roles c B ∧ ClassSet b.toMeets b.zero B₀ p = L}

theorem Stage.nonempty (h : Stage b B₀ c B) : (Represented b B₀ c B).Nonempty := by
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬B ⊆ {c} from
    fun e => h.inf ((Set.finite_singleton _).subset e))
  have cx := h.cl.above hx
  have xc : ¬ x ≤ c := fun e => nx (le_antisymm e cx)
  obtain ⟨j,cj,jx,_,hj⟩ := separator b (h.sub hx) cx xc le_rfl le_rfl cx
  exact ⟨_,(b.cap j c,j),⟨h.cl.down hx cj jx,hj⟩,rfl⟩

theorem Stage.rep_subset {d : D} (h : Stage b B₀ c B)
    (cd : c ≤ d) (ab : A ⊆ B) :
    Represented b B₀ d A ⊆ Represented b B₀ c B := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,_,_,he⟩ := older_fixed h.cl h.sub cd ab (b.bot c) h.orig hp
  exact ⟨q,hq,he⟩

def TopConclusion (b : Basis D) (B₀ : Set D) : Prop :=
  ∀ {c B}, Stage b B₀ c B → ∀ {L}, Maximal (· ∈ Represented b B₀ c B) L →
    (Reps b B₀ c B L).Finite ∧ ∃ p ∈ Reps b B₀ c B L, PrimeAt B p.2

/-- Finite descent, with the maximal-class argument isolated in TopConclusion. -/
theorem finite_of_top (sparse : Sparse b) (few : FewColors b) (cl : Closed b.zero B₀)
    (sub : B₀ ⊆ b.K) (gen : Generated b.zero B₀) (top : TopConclusion b B₀) :
    B₀.Finite := by
  by_contra h
  let R := {C | ∃ d A, Stage b B₀ d A ∧ Represented b B₀ d A = C}
  have f0 := few cl sub gen
  have fR : R.Finite := by
    apply f0.powerset.subset
    rintro C ⟨d,A,ha,rfl⟩
    rintro L ⟨p,hp,rfl⟩
    obtain ⟨q,hq,_,_,e⟩ := older cl sub (b.bot d) ha.orig hp
    exact ⟨q,hq,e⟩
  obtain ⟨U,_,hu⟩ := get_stage sparse cl sub (Set.Subset.refl _) gen h
  obtain ⟨C,⟨c,B,hs,rfl⟩,least⟩ := fR.exists_minimal
    ⟨_,b.zero,U,hu,rfl⟩
  have fC : (Represented b B₀ c B).Finite := by
    apply f0.subset
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,_,_,e⟩ := older cl sub (b.bot c) hs.orig hp
    exact ⟨q,hq,e⟩
  obtain ⟨L,hL⟩ := fC.exists_maximal hs.nonempty
  have reps := (top hs hL).1
  let used := fun d : D => {p | p ∈ Reps b B₀ c B L ∧ p.2 ≤ d}
  let Uset := {S | ∃ d A, c ≤ d ∧ A ⊆ B ∧ Stage b B₀ d A ∧ used d = S}
  have fU : Uset.Finite := by
    apply reps.powerset.subset
    rintro S ⟨d,A,_,_,_,rfl⟩ p hp
    exact hp.1
  obtain ⟨S,⟨d,A,cd,ab,ha,rfl⟩,maxU⟩ := fU.exists_maximal
    ⟨_,c,B,le_rfl,Set.Subset.refl _,hs,rfl⟩
  have rle := hs.rep_subset cd ab
  have same : Represented b B₀ d A = Represented b B₀ c B :=
    Set.Subset.antisymm rle (least ⟨d,A,ha,rfl⟩ rle)
  have hl' : Maximal (· ∈ Represented b B₀ d A) L := by rw [same]; exact hL
  obtain ⟨p,⟨hp,ep⟩,prime⟩ := (top ha hl').2
  have dp : d < p.2 := lt_of_le_of_lt hp.2.base hp.2.lt
  obtain ⟨A',a'a,ha'⟩ := ha.next sparse hp.1 dp prime
  have mono : used d ⊆ used p.2 := fun _ hq => ⟨hq.1,hq.2.trans dp.le⟩
  have reverse : used p.2 ⊆ used d :=
    maxU ⟨p.2,A',cd.trans dp.le,a'a.trans ab,ha',rfl⟩ mono
  obtain ⟨q,hq,qp,qn,eq⟩ := older_fixed hs.cl hs.sub cd ab (b.bot c) hs.orig hp
  exact qn (reverse (show q ∈ used p.2 from ⟨⟨hq,eq.trans ep⟩,qp⟩)).2

end StableBifiniteness

end

/-! ## StableBifiniteness.Obstruction -/
section
/-!
The maximal-class obstruction from Section 5. Instead of choosing a
minimal down-set of irreducibles, maximize the intersection of two
different low sections, keeping the first maximal one fixed.
-/

universe u
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] {b : Basis D} {c : D}
    {B B₀ : Set D} {p q : D × D} {X : Diagram D} {g x y : X.V → D}

def ManyTypes (b : Basis D) (c : D) (B : Set D) (p q r : D × D) : Prop :=
  ∃ (X : Diagram D) (_ : Tree b.toMeets c B X) (g : X.V → D) (_ : LowBound X c g)
      (i j k : X.V),
    Tag b.toMeets X g i p ∧ Tag b.toMeets X g j q ∧ Tag b.toMeets X g k r ∧
      TwoInput X g i p.2 j q.2 k r.2

def Mixed (b : Basis D) (B₀ : Set D) : Prop :=
  ∃ p ∈ Roles b.zero B₀, ∃ q ∈ Roles b.zero B₀, ∃ r ∈ Roles b.zero B₀,
    ClassSet b.toMeets b.zero B₀ p = ClassSet b.toMeets b.zero B₀ r ∧
    ClassSet b.toMeets b.zero B₀ q = ClassSet b.toMeets b.zero B₀ r ∧
    ManyTypes b b.zero B₀ p q r

theorem old_tag (cl : Closed b.zero B₀) (sub : B₀ ⊆ b.K) (orig : B ⊆ B₀)
    (t : Tree b.toMeets c B X) (hg : LowBound X c g) {i : X.V}
    (hp : p ∈ Roles c B) (h : Tag b.toMeets X g i p) :
    ∃ q ∈ Roles b.zero B₀, ClassSet b.toMeets b.zero B₀ q =
      ClassSet b.toMeets b.zero B₀ p ∧ Tag b.toMeets X g i q ∧
      ∀ s, X.sat s → g ≤ s → (p.2 ≤ s i ↔ q.2 ≤ s i) := by
  have hj := hp.2
  have hpb := orig hp.1
  obtain ⟨a,ca,ap,na,ha⟩ := separator b (sub hpb) (b.bot p.2)
    hj.lt.not_ge (b.bot p.1) le_rfl hj.lt.le
  have eq : b.cap a (g i) = b.cap a p.1 := by
    rw [← h.2,b.cut' ap h.1 (t.bound hg.1 i)]
  refine ⟨(b.cap a p.1,a),⟨cl.down hpb ca ap,ha⟩,
    cls_eq_of_subinterval hj hpb cl (b.bot c) ca ap na,⟨ap.trans h.1,eq⟩,?_⟩
  intro s hs gs
  have sw := t.bound hs i
  constructor
  · exact fun he => ap.trans he
  intro he
  have e := b.lb h.1 sw hj.above ((hg.2 i).trans (gs i))
  have nc : ¬ b.cap p.2 (s i) ≤ p.1 :=
    fun r => na ((b.lb h.1 sw ap he).trans r)
  exact (hj.eq_hi e (b.l h.1 sw) nc).ge.trans (b.r h.1 sw)

theorem mixed_of_relative (cl : Closed b.zero B₀) (sub : B₀ ⊆ b.K)
    (orig : B ⊆ B₀) {r : D × D} (hp : p ∈ Roles c B) (hq : q ∈ Roles c B)
    (hr : r ∈ Roles c B)
    (ep : ClassSet b.toMeets b.zero B₀ p = ClassSet b.toMeets b.zero B₀ r)
    (eq : ClassSet b.toMeets b.zero B₀ q = ClassSet b.toMeets b.zero B₀ r)
    (many : ManyTypes b c B p q r) : Mixed b B₀ := by
  obtain ⟨X,t,g,hg,i,j,k,ti,tj,tk,force,ni,nj⟩ := many
  obtain ⟨p',hp',ep',ti',fi⟩ := old_tag cl sub orig t hg hp ti
  obtain ⟨q',hq',eq',tj',fj⟩ := old_tag cl sub orig t hg hq tj
  obtain ⟨r',hr',er',tk',fk⟩ := old_tag cl sub orig t hg hr tk
  refine ⟨p',hp',q',hq',r',hr',ep'.trans (ep.trans er'.symm),
    eq'.trans (eq.trans er'.symm),X,t.weaken (b.bot c) orig,g,⟨hg.1,fun _ => b.bot _⟩,
    i,j,k,ti',tj',tk',?_,?_,?_⟩
  · intro s hs gs spi sqj
    exact (fk s hs gs).mp (force s hs gs ((fi s hs gs).mpr spi) ((fj s hs gs).mpr sqj))
  · intro h
    exact ni fun s hs gs sp => (fk s hs gs).mpr (h s hs gs ((fi s hs gs).mp sp))
  · intro h
    exact nj fun s hs gs sq => (fk s hs gs).mpr (h s hs gs ((fj s hs gs).mp sq))

def Miss (X : Diagram D) (c : D) (k : X.V) (u : D) :=
  {z | LowBound X c z ∧ z k = u}

theorem maximal_intersection (t : Tree b.toMeets c B X) (sub : B ⊆ b.K)
    {k : X.V} {u : D} {s r : X.V → D}
    (hs : s ∈ Miss X c k u) (hr : r ∈ Miss X c k u)
    (h : ∀ a ∈ Miss X c k u, s ≤ a → r ≤ a → False) :
    ∃ x ∈ Miss X c k u, ∃ y ∈ Miss X c k u, ¬ x ≤ y ∧ ¬ y ≤ x ∧
       ∀ w ∈ Miss X c k u, (fun i => b.cap (x i) (y i)) ≤ w → ¬ w ≤ x →
         (fun i => b.cap (x i) (w i)) ≤ (fun i => b.cap (x i) (y i)) := by
  let S := Miss X c k u
  have fs : S.Finite := (t.finite sub).subset fun _ hv => hv.1.1
  obtain ⟨x,sx,hx,mx⟩ := fs.exists_le_maximal hs
  let T := {w | w ∈ S ∧ ¬ w ≤ x}
  let f : (X.V → D) → (X.V → D) := fun y i => b.cap (x i) (y i)
  have ft : T.Finite := fs.subset fun _ hv => hv.1
  obtain ⟨y,⟨hy,ny⟩,maxy⟩ := ft.exists_maximalFor f T ⟨r,hr,fun rx => h x hx sx rx⟩
  refine ⟨x,hx,y,hy,fun xy => ny (mx hy xy),ny,?_⟩
  intro w hw lw nw
  apply maxy (show w ∈ T from ⟨hw,nw⟩)
  intro i
  have xi := t.bound hx.1.1 i
  exact b.lb xi (t.bound hw.1.1 i) (b.l xi (t.bound hy.1.1 i)) (lw i)

theorem find_tag (cl : Closed c B) (sub : B ⊆ b.K) (t : Tree b.toMeets c B X)
    (hx : LowBound X c x) (hg : LowBound X c g) (xn : ¬ x ≤ g) :
    ∃ p ∈ Roles c B, ∃ i, Tag b.toMeets X g i p ∧ p.2 ≤ x i ∧ ¬ p.2 ≤ g i := by
  classical
  obtain ⟨i,nh⟩ := not_forall.mp (show ¬ ∀ i, x i ≤ g i from xn)
  obtain ⟨a,ca,ax,na,hj⟩ := separator b (sub (t.label i)) (hx.2 i)
    nh (hg.2 i) (t.bound hx.1 i) (t.bound hg.1 i)
  have aw := ax.trans (t.bound hx.1 i)
  exact ⟨(b.cap a (g i),a),⟨cl.down (t.label i) ca aw,hj⟩,i,⟨aw,rfl⟩,ax,na⟩

theorem Tag.increase (t : Tree b.toMeets c B X) (hg : X.sat g) (hx : X.sat x)
    {i : X.V} (h : Tag b.toMeets X g i p) (hp : Jump c p.2 p.1)
    (gx : g ≤ x) (hn : ¬ p.2 ≤ x i) : Tag b.toMeets X x i p := by
  have wi := t.bound hx i
  have ll := h.2.ge.trans (b.r h.1 (t.bound hg i))
  exact ⟨h.1,(b.swap h.1 wi).trans (hp.test b.toMeets wi h.1 (ll.trans (gx i)) hn)⟩

theorem many_implies (cl : Closed c B) (sub : B ⊆ b.K) {r : D × D}
    (hp : p ∈ Roles c B) (hq : q ∈ Roles c B) (hr : r ∈ Roles c B)
    (h : ManyTypes b c B p q r) :
    ClassSet b.toMeets c B r ⊆ ClassSet b.toMeets c B p ∧
    ClassSet b.toMeets c B r ⊆ ClassSet b.toMeets c B q := by
  obtain ⟨X,t,g,hg,i,j,k,ti,tj,tk,force,ni,nj⟩ := h
  constructor
  · obtain ⟨y,hy,gy,qy,ny⟩ := Forces.failure nj
    have by' : LowBound X c y := ⟨hy,fun u => (hg.2 u).trans (gy u)⟩
    have yi := ti.increase t hg.1 hy hp.2 gy (fun py => ny (force y hy gy py qy))
    have yk := tk.increase t hg.1 hy hr.2 gy ny
    exact force_deriv cl sub t by' yi yk hp.2.above hr.2.above
      (fun s hs ys ps => force s hs (gy.trans ys) ps (qy.trans (ys j)))
  · obtain ⟨x,hx,gx,px,nx⟩ := Forces.failure ni
    have bx : LowBound X c x := ⟨hx,fun u => (hg.2 u).trans (gx u)⟩
    have xj := tj.increase t hg.1 hx hq.2 gx (fun qx => nx (force x hx gx px qx))
    have xk := tk.increase t hg.1 hx hr.2 gx nx
    exact force_deriv cl sub t bx xj xk hq.2.above hr.2.above
      (fun s hs xs qs => force s hs (gx.trans xs) (px.trans (xs i)) qs)

theorem many_of_split (cl : Closed c B) (sub : B ⊆ b.K)
    (hp : p ∈ Roles c B) (s : Split b.toMeets c B p) :
    ∃ u ∈ Roles c B, ∃ v ∈ Roles c B, ManyTypes b c B u v p := by
  obtain ⟨X,t,g,r,hg,hr,a,k,_,wk,_,gk,force,ra,rk⟩ := s
  have excl : ∀ w ∈ Miss X c k p.1, g ≤ w → r ≤ w → False := by
    intro w hw gw rw'
    exact hp.2.lt.not_ge ((force w hw.1.1 gw (ra.trans (rw' a))).trans hw.2.le)
  obtain ⟨x,hx,y,hy,nx,ny,mx⟩ := maximal_intersection t sub ⟨hg,gk⟩ ⟨hr,rk⟩ excl
  let G := fun i => b.cap (x i) (y i)
  have bg : LowBound X c G := t.inter hx.1 hy.1
  have gx : G ≤ x := fun i => b.l (t.bound hx.1.1 i) (t.bound hy.1.1 i)
  have gy : G ≤ y := fun i => b.r (t.bound hx.1.1 i) (t.bound hy.1.1 i)
  have eq : G k = p.1 := by
    dsimp [G]
    rw [hx.2,hy.2,b.cap_left le_rfl]
  obtain ⟨u,hu,i,ti,xi,ni⟩ := find_tag cl sub t hx.1 bg (fun e => nx (e.trans gy))
  obtain ⟨v,hv,j,tj,yj,nj⟩ := find_tag cl sub t hy.1 bg (fun e => ny (e.trans gx))
  have tk : Tag b.toMeets X G k p := ⟨wk.ge,by rw [eq,b.cap_right hp.2.lt.le]⟩
  refine ⟨u,hu,v,hv,X,t,G,bg,i,j,k,ti,tj,tk,?_,?_,?_⟩
  · intro w hw gw wi wj
    by_contra hn
    have bw : LowBound X c w := ⟨hw,fun i => (bg.2 i).trans (gw i)⟩
    have wk' := hp.2.greatest (bw.2 k) (lt_of_le_not_ge
      ((t.bound hw k).trans wk.le) hn)
    have wm : w ∈ Miss X c k p.1 := ⟨bw,le_antisymm wk' (eq.ge.trans (gw k))⟩
    have wn : ¬ w ≤ x := fun wx => nj (b.lb (t.bound hx.1.1 j)
      (t.bound hy.1.1 j) (wj.trans (wx j)) yj)
    exact ni ((b.lb (t.bound hx.1.1 i) (t.bound hw i) xi wi).trans (mx w wm gw wn i))
  · intro f
    exact hp.2.lt.not_ge ((f x hx.1.1 gx xi).trans hx.2.le)
  · intro f
    exact hp.2.lt.not_ge ((f y hy.1.1 gy yj).trans hy.2.le)

theorem mixed_of_split (cl : Closed b.zero B₀) (sub : B₀ ⊆ b.K)
    (st : Stage b B₀ c B) (hp : p ∈ Roles c B)
    (max : Maximal (· ∈ Represented b B₀ c B) (ClassSet b.toMeets b.zero B₀ p))
    (s : Split b.toMeets c B p) : Mixed b B₀ := by
  obtain ⟨u,hu,v,hv,h⟩ := many_of_split st.cl st.sub hp s
  obtain ⟨l,r⟩ := many_implies st.cl st.sub hu hv hp h
  have l' := cls_to_old (b.bot c) st.orig l
  have r' := cls_to_old (b.bot c) st.orig r
  exact mixed_of_relative cl sub st.orig hu hv hp
    (Set.Subset.antisymm (max.2 ⟨u,hu,rfl⟩ l') l')
    (Set.Subset.antisymm (max.2 ⟨v,hv,rfl⟩ r') r') h

end StableBifiniteness

end

/-! ## StableBifiniteness.Maximal -/
section
/-!
Relative classes inside a maximal original class are singletons.
In a one-vertex lattice a maximal element avoiding j supplies all
implications required for the proof of primality (Lemma 5.3).
-/

universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] {b : Basis D} {c : D}
    {B B₀ : Set D} {p q : D × D} {L : Set (D × D)}

theorem maximal_unique (cl : Closed b.zero B₀) (sub : B₀ ⊆ b.K)
    (st : Stage b B₀ c B) (nomix : ¬ Mixed b B₀)
    (mx : Maximal (· ∈ Represented b B₀ c B) L)
    (hp : p ∈ Reps b B₀ c B L) (hq : q ∈ Reps b B₀ c B L)
    (eq : ClassSet b.toMeets c B p = ClassSet b.toMeets c B q) : p = q := by
  have f := flow_of_class st.cl st.sub hp.1 hq.1 eq.ge
  have g := flow_of_class st.cl st.sub hq.1 hp.1 eq.le
  have le : p.2 ≤ q.2 := by
    by_contra hn
    have ms : Maximal (· ∈ Represented b B₀ c B) (ClassSet b.toMeets b.zero B₀ p) :=
      hp.2.symm ▸ mx
    exact nomix (mixed_of_split cl sub st hp.1 ms (loop_split hp.1 hq.1 hn f g))
  have ge : q.2 ≤ p.2 := by
    by_contra hn
    have ms : Maximal (· ∈ Represented b B₀ c B) (ClassSet b.toMeets b.zero B₀ q) :=
      hq.2.symm ▸ mx
    exact nomix (mixed_of_split cl sub st hq.1 ms (loop_split hq.1 hp.1 hn g f))
  have e := le_antisymm le ge
  have j : Jump c p.2 q.1 := e.symm ▸ hq.1.2
  exact Prod.ext (hp.1.2.unique j) e

theorem prime_of_unique (cl : Closed c B) (sub : B ⊆ b.K)
    (hp : p ∈ Roles c B)
    (unique : ∀ q ∈ Roles c B, ClassSet b.toMeets c B p ⊆
      ClassSet b.toMeets c B q → q = p) : PrimeAt B p.2 := by
  intro x y w hx hy m pw
  have hw := cl.join hx hy m
  have hj := hp.2
  let S := {z | p.1 ≤ z ∧ z ≤ w ∧ ¬ p.2 ≤ z}
  have fs : S.Finite := (b.finite (sub hw)).subset fun _ h => h.2.1
  obtain ⟨d,⟨ld,dw,nd⟩,md⟩ := fs.exists_maximal
    ⟨p.1,le_rfl,hj.lt.le.trans pw,hj.lt.not_ge⟩
  have cd := hj.base.trans ld
  have hd := cl.down hw cd dw
  have catch_le : ∀ z ∈ B, z ≤ w → ¬ p.2 ≤ z → z ≤ d := by
    intro z hz zw nz
    by_contra hn
    obtain ⟨a,ca,az,na,ja⟩ :=
      separator b (sub hw) (cl.above hz) hn cd zw dw
    obtain ⟨u,mu,uw⟩ := b.local_join (sub hw) (az.trans zw) dw
    have pu : p.2 ≤ u := by
      by_contra n
      exact na (mu.left.trans (md ⟨ld.trans mu.right,uw,n⟩ mu.right))
    let q := (b.cap a d,a)
    have hq : q ∈ Roles c B := ⟨cl.down hz ca az,ja⟩
    have dj : Deriv b.toMeets c B q.1 q.2 (b.cap d d) d := by
      rw [b.cap_left le_rfl]
      exact .diag hd
    have du : Deriv b.toMeets c B q.1 q.2 d u :=
      .join cd mu.right mu .seed dj
    have eq := unique q hq (cls_le.mpr (by
      have cut := du.restrict hj.above pu
      rw [b.swap pw dw,hj.test b.toMeets dw pw ld nd] at cut
      exact cut))
    exact nz ((congrArg Prod.snd eq).ge.trans az)
  by_cases h : p.2 ≤ x
  · exact Or.inl h
  right
  by_contra n
  exact nd (pw.trans (m.least (catch_le x hx m.left h) (catch_le y hy m.right n) dw))

theorem top_of_no_mixed (cl : Closed b.zero B₀) (sub : B₀ ⊆ b.K)
    (few : FewColors b) (nomix : ¬ Mixed b B₀) : TopConclusion b B₀ := by
  intro c B st L mx
  have fin := few st.cl st.sub st.gen
  have inj : Set.InjOn (ClassSet b.toMeets c B) (Reps b B₀ c B L) :=
    fun _ hp _ hq eq => maximal_unique cl sub st nomix mx hp hq eq
  have rf : (Reps b B₀ c B L).Finite :=
    (fin.subset (Set.image_mono (show Reps b B₀ c B L ⊆ Roles c B from
      fun _ h => h.1))).of_finite_image inj
  have ne : (Reps b B₀ c B L).Nonempty := by
    obtain ⟨p,hp,e⟩ := mx.1
    exact ⟨p,hp,e⟩
  obtain ⟨p,hp,mp⟩ := rf.exists_maximalFor (ClassSet b.toMeets c B) _ ne
  refine ⟨rf,p,hp,prime_of_unique st.cl st.sub hp.1 ?_⟩
  intro q hq e
  have eq := cls_to_old (b.bot c) st.orig e
  have le : L ⊆ ClassSet b.toMeets b.zero B₀ q := hp.2 ▸ eq
  have qr : q ∈ Reps b B₀ c B L :=
    ⟨hq, Set.Subset.antisymm (mx.2 ⟨q,hq,rfl⟩ le) le⟩
  exact inj qr hp (Set.Subset.antisymm (mp qr e) e)

/-- Proposition 5.1 before changing labels by the converters of Lemma 4.1. -/
theorem mixed_of_infinite (cl : Closed b.zero B₀) (sub : B₀ ⊆ b.K)
    (gen : Generated b.zero B₀) (sparse : Sparse b) (few : FewColors b)
    (h : B₀.Infinite) : Mixed b B₀ := by
  by_contra hn
  exact h (finite_of_top sparse few cl sub gen (top_of_no_mixed cl sub few hn))

end StableBifiniteness

end

/-! ## StableBifiniteness.Uniform -/
section
/-! Converters at marked sites. Only one vertex of a new tree is connected. -/

universe u
namespace StableBifiniteness

variable {D : Type u} [PartialOrder D] {b : Basis D} {c : D} {B : Set D}
    {X Y : Diagram D} {p q r : D × D} {g x : X.V → D}

theorem Tag.low (t : Tree b.toMeets c B X) (hg : X.sat g) {i : X.V}
    (tag : Tag b.toMeets X g i p) (hj : Jump c p.2 p.1)
    (hx : X.sat x) (gx : g ≤ x) (hn : ¬ p.2 ≤ x i) : b.cap (x i) p.2 = p.1 :=
  (b.swap (t.bound hx i) tag.1).trans (tag.increase t hg hx hj gx hn).2

section

variable {i j k : X.V} {a z : Y.V} {f : Y.V → D}

/-- The old input p is supplied through a tree accepting u. -/
theorem supply {u : D × D}
    (tx : Tree b.toMeets c B X) (ty : Tree b.toMeets c B Y)
    (hg : LowBound X c g) (hf : LowBound Y c f)
    (hp : Jump c p.2 p.1) (ti : Tag b.toMeets X g i p)
    (wz : Y.w z = p.2) (fz : f z = p.1) (wa : Y.w a = u.2)
    (drive : Forces Y f a u.2 z p.2)
    (gate : TwoInput X g i p.2 j q.2 k r.2) :
    let Z := glue b.toMeets X Y i z p.2
    Tree b.toMeets c B Z ∧ LowBound Z c (Sum.elim g f) ∧
    TwoInput Z (Sum.elim g f) (.inr a) u.2 (.inl j) q.2 (.inl k) r.2 := by
  have fe : b.cap (g i) p.2 = b.cap (f z) p.2 := by
    rw [b.swap (tx.bound hg.1 i) ti.1,ti.2,fz,b.cap_left hp.lt.le]
  refine ⟨.link tx ty hp.above ti.1 wz.ge,low_glue hg hf fe,?_,?_,?_⟩
  · intro s hs gs sa sj
    have sz := drive (fun l => s (.inr l)) hs.2.1 (fun l => gs (.inr l)) sa
    have si := (tx.across ty ti.1 wz.ge hs (le_refl p.2)).mpr sz
    exact gate.1 (fun l => s (.inl l)) hs.1 (fun l => gs (.inl l)) si sj
  · intro force
    obtain ⟨x,hx,gx,xi,nx⟩ := Forces.failure gate.2.1
    have eq : b.cap (x i) p.2 = b.cap (Y.w z) p.2 := by rw [b.cap_right xi,wz,b.cap_left le_rfl]
    apply nx
    refine force (Sum.elim x Y.w) ⟨hx,ty.top,eq⟩ ?_ wa.ge
    rintro (l|l)
    · exact gx l
    · exact ty.bound hf.1 l
  · intro force
    obtain ⟨x,hx,gx,xj,nx⟩ := Forces.failure gate.2.2
    have ni : ¬ p.2 ≤ x i := fun xi => nx (gate.1 x hx gx xi xj)
    have eq : b.cap (x i) p.2 = b.cap (f z) p.2 := by
      rw [ti.low tx hg.1 hp hx gx ni,fz,b.cap_left hp.lt.le]
    apply nx
    refine force (Sum.elim x f) ⟨hx,hf.1,eq⟩ ?_ xj
    rintro (l|l)
    · exact gx l
    · exact le_rfl

theorem two_swap (gate : TwoInput X g i p.2 j q.2 k r.2) :
    TwoInput X g j q.2 i p.2 k r.2 :=
  ⟨fun s hs gs qj pi => gate.1 s hs gs pi qj,gate.2.2,gate.2.1⟩
end

def Binary (m : Meets D) (c : D) (B : Set D) (p : D × D) : Prop :=
  ∃ (X : Diagram D) (_ : Tree m c B X) (g : X.V → D) (_ : LowBound X c g)
      (a d z : X.V), X.w a = p.2 ∧ X.w d = p.2 ∧ X.w z = p.2 ∧
      g a = p.1 ∧ g d = p.1 ∧ g z = p.1 ∧
      TwoInput X g a p.2 d p.2 z p.2

theorem uniformity (hp : p ∈ Roles c B) (hq : q ∈ Roles c B)
    (hr : r ∈ Roles c B) (h : ManyTypes b c B p q r)
    (fp : Flow b.toMeets c B r p) (fq : Flow b.toMeets c B r q) :
    Binary b.toMeets c B r := by
  obtain ⟨X,tx,g,hg,i,j,k,ti,tj,tk,gate⟩ := h
  obtain ⟨P,tp,f,hf,a,z,wa,fa,wz,fz,drive⟩ := fp
  obtain ⟨Q,tq,l,hl,d,y,wd,ld,wy,ly,drive'⟩ := fq
  let X' := glue b.toMeets X P i z p.2
  let g' : X'.V → D := Sum.elim g f
  obtain ⟨tx',hg',gate'⟩ := supply (q := q) (r := r) (u := r) tx tp hg hf hp.2 ti
    wz fz wa drive gate
  have tj' : Tag b.toMeets X' g' (.inl j) q := tj
  let Y := glue b.toMeets X' Q (.inl j) y q.2
  let h' : Y.V → D := Sum.elim g' l
  obtain ⟨ty,hy,gate''⟩ := supply (q := r) (r := r) (u := r) tx' tq hg' hl hq.2 tj'
    wy ly wd drive' (two_swap (p := r) (q := q) (r := r) gate')
  let u : Y.V := .inr d
  let v : Y.V := .inl (.inr a)
  let w : Y.V := .inl (.inl k)
  have tw : Tag b.toMeets Y h' w r := tk
  let R := single r.2
  let gR : R.V → D := fun _ => r.1
  have tr : Tree b.toMeets c B R := .pt hr.1
  have br : LowBound R c gR := ⟨hr.2.lt.le,fun _ => hr.2.base⟩
  have ee : b.cap (h' w) r.2 = b.cap (gR ()) r.2 :=
    (b.swap (ty.bound hy.1 w) tw.1).trans (tw.2.trans (b.cap_left hr.2.lt.le).symm)
  let Z := glue b.toMeets Y R w () r.2
  have gat : TwoInput Y h' u r.2 v r.2 w r.2 := gate''
  refine ⟨Z,.link ty tr hr.2.above tw.1 le_rfl,
    Sum.elim h' gR,low_glue hy br ee,.inl u,.inl v,.inr (),
    wd,wa,rfl,ld,fa,rfl,?_,?_,?_⟩
  · intro s hs gs hu hv
    exact (ty.across tr tw.1 (a := w) (b := ()) (show r.2 ≤ R.w () from le_rfl) hs le_rfl).mp
      (gat.1 (fun j => s (.inl j)) hs.1 (fun j => gs (.inl j)) hu hv)
  · intro force
    obtain ⟨s,hs,gs,ha,na⟩ := Forces.failure gat.2.1
    have eq := tw.low ty hy.1 hr.2 hs gs na
    have se : b.cap (s w) r.2 = b.cap (gR ()) r.2 := eq.trans (b.cap_left hr.2.lt.le).symm
    apply hr.2.lt.not_ge
    refine force (Sum.elim s gR) ⟨hs,br.1,se⟩ ?_ ha
    rintro (j|j)
    · exact gs j
    · exact le_rfl
  · intro force
    obtain ⟨s,hs,gs,ha,na⟩ := Forces.failure gat.2.2
    have eq := tw.low ty hy.1 hr.2 hs gs na
    have se : b.cap (s w) r.2 = b.cap (gR ()) r.2 := eq.trans (b.cap_left hr.2.lt.le).symm
    apply hr.2.lt.not_ge
    refine force (Sum.elim s gR) ⟨hs,br.1,se⟩ ?_ ha
    rintro (j|j)
    · exact gs j
    · exact le_rfl

/-- The statement of Proposition 5.1 with the two finiteness lemmas of
Section 3 and the order-theoretic consequences of M and I as inputs. -/
theorem binary_of_infinite (cl : Closed b.zero B) (sub : B ⊆ b.K)
    (gen : Generated b.zero B) (sparse : Sparse b) (few : FewColors b)
    (h : B.Infinite) : ∃ r ∈ Roles b.zero B, Binary b.toMeets b.zero B r := by
  obtain ⟨p,hp,q,hq,r,hr,ep,eq,many⟩ := mixed_of_infinite cl sub gen sparse few h
  exact ⟨r,hr,uniformity hp hq hr many (flow_of_class cl sub hr hp ep.le)
    (flow_of_class cl sub hr hq eq.le)⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.ClassBound -/
noncomputable section
/-! Finiteness of the interval classes at all bottoms, without assuming
that the two-element chain is an object of the given category. -/
universe u
namespace StableBifiniteness
open Set
variable {X : Type u} [PartialOrder X] [Cpo X] {c : X} {B A : Set X}

def Envelope (c : X) (B : Set X) : Set (Box X) :=
  {f | f true ∈ B ∧ c ≤ f false}

theorem envelope_closed (h : Closed c B) : Closed (Hom.const Bool c) (Envelope c B) := by
  refine ⟨⟨h.base,le_rfl⟩,fun _ hf => const_box_le.mpr hf.2,?_,?_⟩
  · intro f g hg cf fg
    have cl := const_box_le.mp cf
    exact ⟨h.down hg.1 (cl.trans box_order) (fg.1 true),cl⟩
  intro f g w hf hg m
  exact ⟨h.join hf.1 hg.1 (box_mub m),hf.2.trans (m.left.1 false)⟩

theorem envelope_finite (good : Good X) (f : B.Finite) (sub : B ⊆ good.basis.K) :
    (Envelope c B).Finite := by
  let E := fun h : Box X => (h false,h true)
  have inj : Set.InjOn E (Envelope c B) :=
    fun _ _ _ _ e => box_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  apply Set.Finite.of_finite_image (f := E) _ inj
  apply (f.biUnion (t := fun a => (fun t => (t,a)) '' Iic a)
    (fun _ h => (good.fin _ (sub h)).image _)).subset
  rintro _ ⟨k,hk,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨k true,hk.1,k false,box_order,rfl⟩

theorem envelope_gen (good : Good X) (clB : Closed c B) (sub : B ⊆ good.basis.K)
    (gen : Generated c B) : Generated (Hom.const Bool c) (Envelope c B) := by
  obtain ⟨S,fs,sb,gs⟩ := gen
  refine ⟨Envelope c S,envelope_finite good fs (sb.trans sub),
    fun _ h => ⟨sb h.1,h.2⟩,?_⟩
  intro U cl su
  let T := {x | c ≤ x ∧ ∀ f : Box X, f true = x → c ≤ f false → f ∈ U}
  have ct : Closed c T := by
    refine ⟨⟨le_rfl,?_⟩,fun _ h => h.1,?_,?_⟩
    · intro f h l
      have e : f = Hom.const Bool c := box_ext (le_antisymm (box_order.trans h.le) l) h
      exact e.symm ▸ cl.base
    · intro x y hy cx xy
      refine ⟨cx,?_⟩
      intro f h l
      have ly := (box_order (f := f)).trans (h.le.trans xy)
      have k := hy.2 (box ly) (box_hi ly) (l.trans (box_lo ly).ge)
      apply cl.down k (const_box_le.mpr l)
      refine box_le.mpr ⟨(h.le.trans xy).trans (box_hi ly).ge,?_⟩
      rw [box_lo,Cpo.m.cap_right box_order]
    intro x y w tx ty m
    refine ⟨tx.1.trans m.left,?_⟩
    intro f fw lf
    obtain ⟨g,gf,gx⟩ := box_cut f (m.left.trans fw.ge)
    obtain ⟨k,kf,ky⟩ := box_cut f (m.right.trans fw.ge)
    have gl : c ≤ g false := by
      rw [(box_le.mp gf).2]
      exact Cpo.m.lb (gf.1 true) box_order (tx.1.trans gx.ge) lf
    have kl : c ≤ k false := by
      rw [(box_le.mp kf).2]
      exact Cpo.m.lb (kf.1 true) box_order (ty.1.trans ky.ge) lf
    exact cl.join (tx.2 g gx gl) (ty.2 k ky kl)
      (box_mub_of gf kf (by rw [gx,ky,fw]; exact m))
  have bt : B ⊆ T := gs T ct (fun x hx => ⟨clB.above (sb hx),fun _ e l =>
      su ⟨e.symm ▸ hx,l⟩⟩)
  exact fun f hf => (bt hf.1).2 f rfl hf.2

def Derived (c : X) (B : Set X) (p : X × X) : Set (Box X) :=
  {f | Deriv Cpo.m c B p.1 p.2 (f false) (f true)}

theorem derived_part (h : Closed c B) {p : X × X} (hp : p ∈ Roles c B) :
    Derived c B p ∈ ClosedParts (Hom.const Bool c) (Envelope c B) := by
  have sub : Derived c B p ⊆ Envelope c B := by
    intro f hf
    have v := Deriv.valid hf h hp.1 hp.2.base hp.2.lt.le
    exact ⟨v.1,v.2.1⟩
  refine ⟨⟨.diag h.base,fun f hf => const_box_le.mpr (sub hf).2,?_,?_⟩,sub⟩
  · intro f g hg cf fg
    have d := Deriv.restrict hg (cf.1 true) (fg.1 true)
    rw [← (box_le.mp fg).2] at d
    exact d
  intro f g w hf hg m
  apply Deriv.join ((sub hf).2.trans (m.left.1 false)) box_order (box_mub m)
  · rw [← (box_le.mp m.left).2]
    exact hf
  · rw [← (box_le.mp m.right).2]
    exact hg

theorem cls_from_derived (h : Closed c B) {p : X × X} (hp : p ∈ Roles c B) :
    ClassSet Cpo.m c B p = (fun f : Box X => (f false,f true)) '' Derived c B p := by
  apply Set.Subset.antisymm
  · intro q hq
    have d := (Deriv.valid hq h hp.1 hp.2.base hp.2.lt.le).2.2
    refine ⟨box d, ?_,Prod.ext (box_lo d) (box_hi d)⟩
    change Deriv Cpo.m c B p.1 p.2 (box d false) (box d true)
    rw [box_lo,box_hi]
    exact hq
  · rintro _ ⟨f,hf,rfl⟩
    exact hf

theorem few_of_box (good : Good X) (ap : ApproxAt (Box X)) :
    FewColors good.basis := by
  intro c B cl sub gen
  have hsub : Envelope c B ⊆ (box_good good).basis.K :=
    fun _ hf => compact_of_top (sub hf.1)
  have sf := sparse (box_good good) ap (envelope_closed cl) hsub
    (envelope_gen good cl sub gen)
  let F := fun S : Set (Box X) => (fun f : Box X => (f false,f true)) '' S
  apply (sf.image F).subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨Derived c B p,derived_part cl hp,(cls_from_derived cl hp).symm⟩

/-- Proposition 5.1 with the two finiteness inputs now discharged from
their function-space hypotheses. -/
theorem binary_from_types (good : Good X)
    (e1 : Algebraic (End X)) (i1 : Finitary (End X))
    (e2 : Algebraic (End (End X))) (i2 : Finitary (End (End X)))
    (cl : Closed Cpo.zero B) (sub : ∀ x ∈ B, Compact x)
    (gen : Generated Cpo.zero B) (h : B.Infinite) :
    ∃ r ∈ Roles Cpo.zero B, Binary Cpo.m Cpo.zero B r := by
  obtain ⟨x,hx,ne⟩ := Set.not_subset.mp
    (show ¬ B ⊆ {Cpo.zero} from fun u => h ((Set.finite_singleton _).subset u))
  have r2 := two_retract (sub x hx) (fun h => ne (le_antisymm h (Cpo.bot _)))
  have r : Retract (Box X) (End X) := r2.arrow (Retract.refl X)
  exact binary_of_infinite (b := good.basis) cl (fun _ hx => sub _ hx) gen
    (sparse good (approxAt_retract (Retract.refl X) e1 i1))
    (few_of_box good (approxAt_retract r e2 i2)) h

end StableBifiniteness

end

/-! ## StableBifiniteness.Cone -/
noncomputable section
/-! Upper cones and the stable retraction when the lower endpoint is compact. -/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {c : D}
abbrev Cone (c : D) := {x : D // c ≤ x}

namespace Cone
variable {x y w : Cone c} {s : Set (Cone c)}

omit [Cpo D] in
theorem mono : Monotone (Subtype.val : Cone c → D) := fun _ _ h => h

omit [Cpo D] in
theorem lub (hs : Asc s) (l : IsLUB s x) :
    IsLUB (Subtype.val '' s) x.val := by
  constructor
  · rintro _ ⟨_,h,rfl⟩
    exact l.1 h
  intro z hz
  obtain ⟨v,hv⟩ := hs.ne
  have cz := v.property.trans (hz ⟨v,hv,rfl⟩)
  have bound : (⟨z,cz⟩ : Cone c) ∈ upperBounds s := fun {_} h => hz ⟨_,h,rfl⟩
  exact l.2 bound

open Classical in
def meet (x y : Cone c) : Cone c :=
  if h : c ≤ (x.val ⊓ₛ y.val) then ⟨_,h⟩ else ⟨c,le_rfl⟩

theorem val_meet (hx : x ≤ w) (hy : y ≤ w) : (meet x y).val = (x.val ⊓ₛ y.val) := by
  have h := Cpo.m.lb (show x.val ≤ w.val from hx) (show y.val ≤ w.val from hy)
    x.property y.property
  unfold meet
  rw [dite_eq_left h]

instance : Cpo (Cone c) where
  zero := ⟨c,le_rfl⟩
  bot := fun v => v.property
  m := ⟨meet,by
    intro v x y w hx hy
    change v.val ≤ (meet x y).val ↔ _
    rw [val_meet hx hy]
    exact Cpo.m.le_cap (show x.val ≤ w.val from hx) (show y.val ≤ w.val from hy)⟩
  complete := by
    intro s hs
    obtain ⟨z,l⟩ := Cpo.complete (hs.image mono)
    obtain ⟨v,hv⟩ := hs.ne
    have cz := v.property.trans (l.1 ⟨_,hv,rfl⟩)
    refine ⟨⟨z,cz⟩,fun {_} h => l.1 ⟨_,h,rfl⟩,?_⟩
    intro b hb
    have bound : b.val ∈ upperBounds (Subtype.val '' s) := by
      rintro _ ⟨_,h,rfl⟩
      exact hb h
    exact l.2 bound
  continuous := by
    intro s x y w t hs l hx hy h
    change (meet y x).val ≤ t.val
    rw [val_meet hy hx]
    apply Cpo.continuous (hs.image mono) (lub hs l)
      (show x.val ≤ w.val from hx) (show y.val ≤ w.val from hy)
    rintro _ ⟨a,ha,rfl⟩
    rw [← val_meet hy ((l.1 ha).trans hx)]
    exact h a ha

omit [Cpo D] in
theorem compact (h : Compact x.val) : Compact x := by
  intro s v hs l xv
  obtain ⟨_,⟨a,ha,rfl⟩,e⟩ := h (hs.image mono) (lub hs l) xv
  exact ⟨a,ha,e⟩

omit [Cpo D] in
theorem small (h : (Iic x.val).Finite) : (Iic x).Finite :=
  (h.preimage (Set.injOn_of_injective Subtype.val_injective)).subset fun _ e => e

def retract (k : Compact c) : Retract (Cone c) D where
  i := {
    val := Subtype.val
    mono := mono
    cont := fun _ _ _ hs l h => (lub hs l).2 (by rintro _ ⟨a,ha,rfl⟩; exact h _ ha)
    stable := by
      intro a b w z l r h g
      change z ≤ (meet a b).val
      rw [val_meet l r]
      exact Cpo.m.lb (show a.val ≤ w.val from l) (show b.val ≤ w.val from r) h g }
  r := {
    val := fun v => ⟨clip k v,clip_lower k v⟩
    mono := fun _ _ e => (clip k).mono e
    cont := fun _ _ _ hs l h => (clip k).cont hs l h
    stable := fun _ _ _ _ l r h g => (clip k).stable l r h g }
  ri := fun x => Subtype.ext (clip_fix k x.property)

end Cone
end StableBifiniteness

end

/-! ## StableBifiniteness.Three -/
noncomputable section
/-! Section 6. The abstract three-atom conditions and the rectangle of tests. -/
universe u v
namespace StableBifiniteness
open Set

inductive Port where
  | A | B | C
  deriving DecidableEq
instance : Fintype Port :=
  ⟨{.A,.B,.C},by intro x; cases x <;> simp⟩

def cycle : Port → Port
  | .A => .B
  | .B => .C
  | .C => .A

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
   {h K a b v : Y}

def Atom (a : Y) := Jump Cpo.zero a Cpo.zero

def Fires (h K a b : Y) : Prop :=
  ∀ w, w ≤ h → K ≤ w → a ≤ w → b ≤ w

def Misses (U : Port → Y) (K : Y) := ∀ i, ¬ U i ≤ K

structure Test (h : Y) (U : Port → Y) : Prop where
  small : (Iic h).Finite
  compact : ∀ v ≤ h, Compact v
  below : ∀ i, U i ≤ h
  atom : ∀ i, Atom (U i)
  ring : ∀ i, ∃ K ≤ h, Misses U K ∧ Fires h K (U i) (U (cycle i))
  both : ∃ K ≤ h, Misses U K ∧
    (∀ w, w ≤ h → K ≤ w → U .A ≤ w → U .B ≤ w → U .C ≤ w) ∧
    ¬ Fires h K (U .A) (U .C) ∧ ¬ Fires h K (U .B) (U .C)
  strict : ∃ i j, ∃ K ≤ h, Misses U K ∧ Fires h K (U i) (U j) ∧ ¬ Fires h K (U j) (U i)

theorem Atom.zero (at' : Atom a) (va : v ≤ a) (av : ¬ a ≤ v) : v ≤ Cpo.zero :=
  at'.greatest (Cpo.bot _) (lt_of_le_not_ge va av)

theorem Atom.disjoint (at' : Atom a) (ah : a ≤ h) (bh : b ≤ h) (no : ¬ a ≤ b) :
    a ⊓ₛ b ≤ Cpo.zero :=
  at'.zero (Cpo.m.l ah bh) (fun e => no (e.trans (Cpo.m.r ah bh)))

omit [Cpo Y] in
theorem local_join {w : Y} (f : (Iic w).Finite) (l : a ≤ w) (r : b ≤ w) :
    ∃ k, Mub a b k ∧ k ≤ w := by
  let S := {k | k ≤ w ∧ a ≤ k ∧ b ≤ k}
  have fs : S.Finite := f.subset (fun _ e => e.1)
  obtain ⟨k,⟨kw,ak,bk⟩,mn⟩ := fs.exists_minimal ⟨w,le_rfl,l,r⟩
  exact ⟨k,⟨ak,bk,fun _ l r z => mn ⟨z.trans kw,l,r⟩ z⟩,kw⟩

def rect (N L R J : Y) : Bool × Bool → Y
  | (false,false) => N
  | (true,false) => L
  | (false,true) => R
  | (true,true) => J

def square {L R J : Y} (l : L ≤ J) (r : R ≤ J) : Bool × Bool ⇒ₛ Y := by
  refine finiteHom (rect (L ⊓ₛ R) L R J) ?_ ?_
  · rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ h
    all_goals first | exact le_rfl | exact l | exact r | exact Cpo.m.l l r |
      exact Cpo.m.r l r | exact (Cpo.m.l l r).trans l | exact absurd h (by decide)
  · rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ w z _ _ h k
    all_goals first | exact h | exact k | exact Cpo.m.lb l r h k | exact Cpo.m.lb l r k h

def testBit {x : X} (k : Compact x) : X ⇒ₛ Bool := threshold k (show false ≤ true by decide)

theorem bitOn {x t : X} (k : Compact x) (e : x ≤ t) : testBit k t = true := high k _ e
theorem bitOff {x t : X} (k : Compact x) (e : ¬ x ≤ t) : testBit k t = false := low k _ e

def twoSteps {x y : X} {L R J : Y} (k : Compact x) (l : Compact y) (a : L ≤ J) (b : R ≤ J) :
    X ⇒ₛ Y := (square a b).comp ((testBit k).pair (testBit l))

theorem twoSteps_app {x y : X} {L R J : Y} (k : Compact x) (l : Compact y) (a : L ≤ J)
    (b : R ≤ J) (t : X) :
    twoSteps k l a b t = rect (L ⊓ₛ R) L R J (testBit k t,testBit l t) := rfl

end StableBifiniteness

end

/-! ## StableBifiniteness.Gate -/
noncomputable section
/-! A uniform two-input implication, with its two countersections and
the restriction shared by its three ports in every section. -/
universe u
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] [Cpo D]

abbrev SmallTree (X : Diagram D) := Tree Cpo.m Cpo.zero {x | Compact x} X

structure Gate (D : Type u) [PartialOrder D] [Cpo D] where
  p : D
  u : D
  jump : Jump Cpo.zero p u
  X : Diagram D
  tree : SmallTree X
  site : Port → X.V
  label : ∀ i, X.w (site i) = p
  g : X.V → D
  good : X.sat g
  low : ∀ i, g (site i) = u
  both : TwoInput X g (site .A) p (site .B) p (site .C) p

theorem gate_exists {B : Set D} {r : D × D} (sub : ∀ x ∈ B, Compact x)
    (h : r ∈ Roles Cpo.zero B) (g : Binary Cpo.m Cpo.zero B r) : Nonempty (Gate D) := by
  obtain ⟨X,t,z,hz,a,b,c,wa,wb,wc,la,lb,lc,f⟩ := g
  let atP : Port → X.V
    | .A => a
    | .B => b
    | .C => c
  exact ⟨⟨r.2,r.1,h.2,X,t.weaken le_rfl (fun _ e => sub _ e),atP,
    by rintro (_|_|_); exact wa; exact wb; exact wc,
    z,hz.1,by rintro (_|_|_); exact la; exact lb; exact lc,f⟩⟩

namespace Gate
variable (G : Gate D)

abbrev pick (x : G.X.V → D) (i : Port) := x (G.site i)

theorem small : Compact G.p := (G.label .A) ▸ (G.tree.label (G.site .A))

theorem limit {x : G.X.V → D} (hx : G.X.sat x) (i : Port) :
    G.pick x i ≤ G.p := (G.tree.bound hx _).trans (G.label i).le

theorem is_low {x : G.X.V → D} (hx : G.X.sat x) (gx : G.g ≤ x) {i : Port}
    (h : ¬ G.p ≤ G.pick x i) : G.pick x i = G.u :=
  le_antisymm (G.jump.greatest (Cpo.bot _) (lt_of_le_not_ge (G.limit hx i) h))
    ((G.low i).ge.trans (gx _))

theorem witness_A : ∃ z, G.X.sat z ∧ G.g ≤ z ∧ G.pick z .A = G.p ∧
    G.pick z .B = G.u ∧ G.pick z .C = G.u := by
  obtain ⟨z,hz,gz,a,c⟩ := Forces.failure G.both.2.1
  exact ⟨z,hz,gz,le_antisymm (G.limit hz _) a,
    G.is_low hz gz (fun b => c (G.both.1 z hz gz a b)),G.is_low hz gz c⟩

theorem witness_B : ∃ z, G.X.sat z ∧ G.g ≤ z ∧ G.pick z .A = G.u ∧
    G.pick z .B = G.p ∧ G.pick z .C = G.u := by
  obtain ⟨z,hz,gz,b,c⟩ := Forces.failure G.both.2.2
  exact ⟨z,hz,gz,G.is_low hz gz (fun a => c (G.both.1 z hz gz a b)),
    le_antisymm (G.limit hz _) b,G.is_low hz gz c⟩

def ray (i : Port) := (G.tree.spread (G.site i) (Cpo.bot _) (G.label i).ge).choose

theorem prop (i : Port) : Spread G.X (G.site i) G.p (G.ray i) :=
  (G.tree.spread (G.site i) (Cpo.bot _) (G.label i).ge).choose_spec.1

def cut (i : Port) : D := G.pick (G.ray i) .C
def o := G.cut .A ⊓ₛ G.cut .B

theorem cut_le (i : Port) : G.cut i ≤ G.p := (G.prop i).le _
theorem left : G.o ≤ G.cut .A := Cpo.m.l (G.cut_le .A) (G.cut_le .B)
theorem right : G.o ≤ G.cut .B := Cpo.m.r (G.cut_le .A) (G.cut_le .B)
theorem floor : G.o ≤ G.u := by
  obtain ⟨z,hz,_,e,_,f⟩ := G.witness_A
  exact G.left.trans (((G.prop .A).least hz e.ge _).trans f.le)

theorem op : G.o ≤ G.p := G.floor.trans G.jump.lt.le

theorem same {z : G.X.V → D} (hz : G.X.sat z) {x : D} (xo : x ≤ G.o)
    (i : Port) : x ≤ G.pick z i ↔ x ≤ G.pick z .C := by
  cases i with
  | A => exact (G.prop .A).along _ x (xo.trans G.left) z hz
  | B => exact (G.prop .B).along _ x (xo.trans G.right) z hz
  | C => rfl

theorem uniform {z : G.X.V → D} (hz : G.X.sat z) (i j : Port) :
    (G.pick z i ⊓ₛ G.o) = (G.pick z j ⊓ₛ G.o) := by
  have l : ∀ a b, (G.pick z a ⊓ₛ G.o) ≤ (G.pick z b ⊓ₛ G.o) := by
    intro a b
    have r := Cpo.m.r (G.limit hz a) G.op
    exact Cpo.m.lb (G.limit hz b) G.op
      ((G.same hz r b).mpr ((G.same hz r a).mp (Cpo.m.l (G.limit hz a) G.op))) r
  exact le_antisymm (l i j) (l j i)

end Gate
end StableBifiniteness

end

/-! ## StableBifiniteness.Period -/
noncomputable section
/-! Two copies of the binary tree in series form a period with a cut. -/
universe u
namespace StableBifiniteness
variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D}

theorem match_iff {X Y : Diagram D} {l : X.V} {r : Y.V} {p : D}
    (tx : SmallTree X) (ty : SmallTree Y) (a : X.w l = p) (b : Y.w r = p)
    {z : X.V ⊕ Y.V → D} :
    (glue Cpo.m X Y l r p).sat z ↔ X.sat (fun i => z (.inl i)) ∧
      Y.sat (fun i => z (.inr i)) ∧ z (.inl l) = z (.inr r) := by
  refine ⟨?_,fun ⟨s,t,h⟩ => ⟨s,t,congrArg (fun v => v ⊓ₛ p) h⟩⟩
  intro h
  have s : X.sat (fun i => z (.inl i)) := h.1
  have t : Y.sat (fun i => z (.inr i)) := h.2.1
  have m : (z (.inl l) ⊓ₛ p) = (z (.inr r) ⊓ₛ p) := h.2.2
  have x : z (.inl l) ≤ p := (tx.bound s _).trans a.le
  have y : z (.inr r) ≤ p := (ty.bound t _).trans b.le
  rw [Cpo.m.cap_left x,Cpo.m.cap_left y] at m
  exact ⟨s,t,m⟩

structure Track (G : Gate D) where
  X : Diagram D
  tree : SmallTree X
  l : X.V
  r : X.V
  wl : X.w l = G.p
  wr : X.w r = G.p
  a : X.V → D
  active : X.sat a
  al : a l = G.u
  ar : a r = G.u
  drive : Forces X a l G.p r G.p
  uniform : ∀ z, X.sat z → (z l ⊓ₛ G.o) = (z r ⊓ₛ G.o)

def Cut (T : Track G) : Prop :=
  ∃ z, T.X.sat z ∧ G.p ≤ z T.l ∧ z T.r ≤ G.o

theorem Gate.period (G : Gate D) : ∃ T : Track G, Cut T := by
  let X := glue Cpo.m G.X G.X (G.site .C) (G.site .B) G.p
  let l : X.V := .inl (G.site .A)
  let r : X.V := .inr (G.site .C)
  have glue_iff := @match_iff D _ _ G.X G.X (G.site .C) (G.site .B) G.p G.tree G.tree
    (G.label .C) (G.label .B)
  obtain ⟨x,hx,gx,xa,xb,xc⟩ := G.witness_B
  obtain ⟨y,hy,gy,ya,yb,yc⟩ := G.witness_A
  let a : X.V → D := Sum.elim x y
  have sa : X.sat a := (glue_iff (z := a)).mpr ⟨hx,hy,xc.trans yb.symm⟩
  have force : Forces X a l G.p r G.p := by
    intro z hz az pz
    obtain ⟨s,t,eq⟩ := (glue_iff (z := z)).mp hz
    have v := G.both.1 _ s (fun i => (gx i).trans (az (.inl i))) pz
      (xb.ge.trans (az (.inl _)))
    exact G.both.1 _ t (fun i => (gy i).trans (az (.inr i))) (ya.ge.trans (az (.inr _)))
      (v.trans eq.le)
  have uniform : ∀ z, X.sat z → (z l ⊓ₛ G.o) = (z r ⊓ₛ G.o) := by
    intro z hz
    obtain ⟨s,t,eq⟩ := (glue_iff (z := z)).mp hz
    exact (G.uniform s .A .C).trans ((congrArg (fun d => d ⊓ₛ G.o) eq).trans (G.uniform t .B .C))
  have tx : SmallTree X := .link G.tree G.tree (Cpo.bot _) (G.label _).ge (G.label _).ge
  let T : Track G := ⟨X,tx,l,r,G.label .A,G.label .C,a,sa,xa,yc,force,uniform⟩
  obtain ⟨f,hf,_⟩ := G.tree.spread (G.site .B) (Cpo.bot _)
    ((G.cut_le .A).trans (G.label .B).ge)
  let z : X.V → D := Sum.elim (G.ray .A) f
  have sz : X.sat z := (glue_iff (z := z)).mpr ⟨(G.prop .A).sat,hf.sat,hf.at_root.symm⟩
  have fb := hf.least (G.prop .B).sat ((G.cut_le .A).trans (G.prop .B).at_root.ge)
  exact ⟨T,z,sz,(G.prop .A).at_root.ge,
    Cpo.m.lb (G.cut_le .A) (G.cut_le .B) (hf.le _) (fb _)⟩

namespace Track
variable (T : Track G) {x y : D}

theorem bound_l {z : T.X.V → D} (hz : T.X.sat z) : z T.l ≤ G.p :=
  (T.tree.bound hz _).trans T.wl.le

theorem bound_r {z : T.X.V → D} (hz : T.X.sat z) : z T.r ≤ G.p :=
  (T.tree.bound hz _).trans T.wr.le

theorem from_left (c : Cut T) (l : x ≤ G.p) :
    ∃ f, Spread T.X T.l x f ∧ f T.r = (x ⊓ₛ G.o) := by
  obtain ⟨z,hz,hp,ho⟩ := c
  obtain ⟨f,hf,_⟩ := T.tree.spread T.l (Cpo.bot _) (l.trans T.wl.ge)
  have far := (hf.least hz (l.trans hp) T.r).trans ho
  have s := T.uniform _ hf.sat
  rw [hf.at_root,Cpo.m.cap_left far] at s
  exact ⟨f,hf,s.symm⟩

theorem from_right (c : Cut T) (l : y ≤ G.p) :
    ∃ f, Spread T.X T.r y f ∧ f T.l = (y ⊓ₛ G.o) := by
  obtain ⟨z,hz,hp,ho⟩ := c
  obtain ⟨f,hf,_⟩ := T.tree.spread T.r (Cpo.bot _) (l.trans T.wr.ge)
  have far := ((hf.along T.l _ le_rfl z hz).mpr
    ((hf.le _).trans (l.trans hp))).trans ho
  have s := T.uniform _ hf.sat
  rw [hf.at_root,Cpo.m.cap_left far] at s
  exact ⟨f,hf,s⟩
end Track

end StableBifiniteness

end

/-! ## StableBifiniteness.Connector -/
noncomputable section
/-! A connector consists of two periods. Any entry below a minimally
filled connector is determined by its values at the two terminals. -/
universe u
namespace StableBifiniteness
variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D}

def Trim (T : Track G) (z : T.X.V → D) : Prop :=
  ∀ v, T.X.sat v → v ≤ z → ∀ w, T.X.sat w → v T.l ≤ w T.l → v T.r ≤ w T.r → v ≤ w

structure Connector (G : Gate D) extends Track G where
  fill : ∀ x y, x ≤ G.p → y ≤ G.p → (x ⊓ₛ G.o) = (y ⊓ₛ G.o) →
    ∃ z, X.sat z ∧ z l = x ∧ z r = y ∧ Trim toTrack z

theorem Gate.connector (G : Gate D) : Nonempty (Connector G) := by
  obtain ⟨T,cut⟩ := G.period
  let X := glue Cpo.m T.X T.X T.r T.l G.p
  let l : X.V := .inl T.l
  let r : X.V := .inr T.r
  have e := @match_iff D _ _ T.X T.X T.r T.l G.p T.tree T.tree T.wr T.wl
  let a : X.V → D := Sum.elim T.a T.a
  have tree : SmallTree X := .link T.tree T.tree (Cpo.bot _) T.wr.ge T.wl.ge
  have ha : X.sat a := (e (z := a)).mpr ⟨T.active,T.active,T.ar.trans T.al.symm⟩
  have drive : Forces X a l G.p r G.p := by
    intro z hz az h
    obtain ⟨s,t,eq⟩ := (e (z := z)).mp hz
    exact T.drive _ t (fun i => az (.inr i))
      ((T.drive _ s (fun i => az (.inl i)) h).trans eq.le)
  have unif : ∀ z, X.sat z → (z l ⊓ₛ G.o) = (z r ⊓ₛ G.o) := by
    intro z hz
    obtain ⟨s,t,eq⟩ := (e (z := z)).mp hz
    exact (T.uniform _ s).trans ((congrArg (fun v => v ⊓ₛ G.o) eq).trans (T.uniform _ t))
  let W : Track G := ⟨X,tree,l,r,T.wl,T.wr,a,ha,T.al,T.ar,drive,unif⟩
  refine ⟨W,?_⟩
  intro x y h k m
  obtain ⟨f,hf,r⟩ := T.from_left cut h
  obtain ⟨g,hg,l⟩ := T.from_right cut k
  let z : X.V → D := Sum.elim f g
  have hz : X.sat z := (e (z := z)).mpr ⟨hf.sat,hg.sat,r.trans (m.trans l.symm)⟩
  refine ⟨z,hz,hf.at_root,hg.at_root,?_⟩
  intro v hv vz w hw vl vr
  obtain ⟨h₁,h₂,_⟩ := (e (z := v)).mp hv
  obtain ⟨k₁,k₂,_⟩ := (e (z := w)).mp hw
  rintro (i|i)
  · exact hf.reflect h₁ (fun j => vz (.inl j)) k₁ vl i
  · exact hg.reflect h₂ (fun j => vz (.inr j)) k₂ vr i

namespace Connector
variable (L : Connector G) {x y : D}

theorem inactive (xl : G.u ≤ x) (xp : x ≤ G.p) (yl : G.u ≤ y) (yp : y ≤ G.p) :
    ∃ z, L.X.sat z ∧ z L.l = x ∧ z L.r = y ∧ Trim L.toTrack z :=
  L.fill _ _ xp yp ((Cpo.m.cap_right (G.floor.trans xl)).trans
    (Cpo.m.cap_right (G.floor.trans yl)).symm)

end Connector
end StableBifiniteness

end

/-! ## StableBifiniteness.Skeleton -/
noncomputable section
/-!
The incidence graph is the subdivision of a simple bipartite graph.
A local support either stays in one cell or lies in a star centred
at a piece. Global supports meet every cell.
-/
namespace StableBifiniteness
open Set

structure Skeleton where
  I : Type
  E : Type
  fi : Finite I
  fe : Finite E
  root : I
  node : E → Bool → I
  apart : ∀ e, node e false ≠ node e true
  shade : I → Bool
  bip : ∀ e, shade (node e false) ≠ shade (node e true)
  simple : ∀ e f, node e false = node f false → node e true = node f true → e = f
  orient : ∀ e, shade (node e false) = false
  meets : ∀ i, ∃ e b, node e b = i
  linked : ∀ P : I → Prop, (∀ e, P (node e false) ↔ P (node e true)) →
    ∀ i j, P i ↔ P j

attribute [instance] Skeleton.fi Skeleton.fe

namespace Skeleton
variable {S : Skeleton}

abbrev K (S : Skeleton) := S.I ⊕ S.E

def Adj (S : Skeleton) (i : S.I) (e : S.E) : Prop := ∃ b, S.node e b = i

def Star (S : Skeleton) (T : Set S.K) (i : S.I) : Prop :=
  Sum.inl i ∈ T ∧ (∀ j, Sum.inl j ∈ T → j = i) ∧ (∀ e, Sum.inr e ∈ T → S.Adj i e)

def Only (S : Skeleton) (T : Set S.K) (k : S.K) : Prop := ∀ j ∈ T, j = k

def Full (S : Skeleton) (T : Set S.K) := ∀ k, k ∈ T

def Shape (S : Skeleton) (T : Set S.K) : Prop :=
  S.Full T ∨ (∃ k, S.Only T k) ∨ (∃ i, S.Star T i)

variable {i j k : S.I} {e f : S.E} {T U : Set S.K}

theorem color (S : Skeleton) (e : S.E) (b : Bool) : S.shade (S.node e b) = b := by
  cases b
  · exact S.orient e
  have h := S.bip e
  rw [S.orient] at h
  cases he : S.shade (S.node e true)
  · exact (h he.symm).elim
  · rfl

theorem Adj.fixed (a : S.Adj i e) : S.node e (S.shade i) = i := by
  obtain ⟨b,rfl⟩ := a
  rw [S.color]

theorem Adj.diff (a : S.Adj i e) (b : S.Adj j e) (n : i ≠ j) : S.shade i ≠ S.shade j :=
  fun h => n (a.fixed.symm.trans ((congrArg (S.node e) h).trans b.fixed))

theorem Adj.unique (a : S.Adj i e) (b : S.Adj j e) (n : i ≠ j)
    (c : S.Adj i f) (d : S.Adj j f) : e = f := by
  have x := a.fixed.trans c.fixed.symm
  have y := b.fixed.trans d.fixed.symm
  have ne := a.diff b n
  cases u : S.shade i <;> cases v : S.shade j <;> rw [u,v] at ne <;>
    try exact (ne rfl).elim
  · rw [u] at x
    rw [v] at y
    exact S.simple _ _ x y
  · rw [u] at x
    rw [v] at y
    exact S.simple _ _ y x

theorem Shape.middle (s : S.Shape T) (a : S.Adj i e) (b : S.Adj i f) (ne : e ≠ f)
    (u : Sum.inr e ∈ T) (v : Sum.inr f ∈ T) : Sum.inl i ∈ T := by
  rcases s with h|⟨l,o⟩|⟨j,h⟩
  · exact h _
  · exact (ne (Sum.inr.inj ((o _ u).trans (o _ v).symm))).elim
  by_cases eq : i = j
  · exact eq.symm ▸ h.1
  exact (ne (a.unique (h.2.2 _ u) eq b (h.2.2 _ v))).elim

theorem Shape.several (s : S.Shape T) (a : Sum.inl i ∈ T) (b : Sum.inl j ∈ T)
    (n : i ≠ j) : S.Full T := by
  rcases s with h|⟨l,o⟩|⟨k,h⟩
  · exact h
  · exact (n (Sum.inl.inj ((o _ a).trans (o _ b).symm))).elim
  exact (n ((h.2.1 i a).trans (h.2.1 j b).symm)).elim

theorem Star.meeting (a : S.Star T i) (b : S.Star U j) (n : i ≠ j)
    (p : Touch T U) : ∃ e, Sum.inr e ∈ T ∧ Sum.inr e ∈ U ∧ S.Adj i e ∧ S.Adj j e := by
  obtain ⟨k,h,g⟩ := p
  cases k with
  | inl k => exact (n ((a.2.1 k h).symm.trans (b.2.1 k g))).elim
  | inr e => exact ⟨e,h,g,a.2.2 e h,b.2.2 e g⟩

/-- Two different local centres determine the only connector that can
be shared. A third different local centre is excluded by bipartiteness. -/
theorem centre_pair {ι : Type} (F : ι → Set S.K)
    (p : ∀ s t, Touch (F s) (F t)) (h : ∀ s, S.Full (F s) ∨ ∃ i, S.Star (F s) i)
    {s t : ι} (a : S.Star (F s) i) (b : S.Star (F t) j) (n : i ≠ j) :
    ∃ e, Shared F (.inr e) := by
  obtain ⟨e,_,_,ae,be⟩ := a.meeting b n (p s t)
  refine ⟨e,fun u => ?_⟩
  rcases h u with l|⟨k,c⟩
  · exact l _
  by_cases ki : k = i
  · subst k
    obtain ⟨f,x,_,af,bf⟩ := c.meeting b n (p u t)
    exact (af.unique bf n ae be) ▸ x
  obtain ⟨f,x,_,cf,af⟩ := c.meeting a ki (p u s)
  by_cases kj : k = j
  · subst k
    exact (cf.unique af ki be ae) ▸ x
  obtain ⟨g,_,_,cg,bg⟩ := c.meeting b kj (p u t)
  have x₀ := ae.diff be n
  have x₁ := cf.diff af ki
  have x₂ := cg.diff bg kj
  exfalso
  revert x₀ x₁ x₂
  cases S.shade i <;> cases S.shade j <;> cases S.shade k <;> decide

theorem helly (S : Skeleton) : Helly S.Shape := by
  intro ι F good p
  by_cases h : ∃ s k, S.Only (F s) k
  · obtain ⟨s,k,l⟩ := h
    refine ⟨k,fun t => ?_⟩
    obtain ⟨i,hi,hj⟩ := p s t
    exact l _ hi ▸ hj
  have o : ∀ s, S.Full (F s) ∨ ∃ i, S.Star (F s) i := by
    intro s
    rcases good s with f|⟨k,m⟩|g
    · exact Or.inl f
    · exact (h ⟨s,k,m⟩).elim
    · exact Or.inr g
  by_cases ex : ∃ s i, S.Star (F s) i
  · obtain ⟨s,i,a⟩ := ex
    by_cases q : ∃ t j, S.Star (F t) j ∧ i ≠ j
    · obtain ⟨t,j,b,n⟩ := q
      obtain ⟨e,he⟩ := centre_pair F p o a b n
      exact ⟨_,he⟩
    refine ⟨.inl i,fun t => ?_⟩
    rcases o t with f|⟨j,b⟩
    · exact f _
    have eq : i = j := Classical.byContradiction fun n => q ⟨t,j,b,n⟩
    exact eq.symm ▸ b.1
  refine ⟨.inl S.root,fun t => ?_⟩
  rcases o t with f|⟨j,b⟩
  · exact f _
  exact (ex ⟨t,j,b⟩).elim

theorem connected (S : Skeleton) {ι : Type} (F : ι → Set S.K) (good : ∀ t, S.Shape (F t))
    (P : S.K → Prop) (step : ∀ e b, Shared F (.inl (S.node e b)) →
      Shared F (.inr e) → (P (.inl (S.node e b)) ↔ P (.inr e))) :
    ∀ k l, Shared F k → Shared F l → (P k ↔ P l) := by
  by_cases g : ∀ t, S.Full (F t)
  · have all : ∀ k, Shared F k := fun k t => g t k
    have bridge := fun e b => step e b (all _) (all _)
    have con := S.linked (fun i => P (.inl i))
      (fun e => (bridge e false).trans (bridge e true).symm)
    have eq : ∀ k, P (.inl S.root) ↔ P k := by
      rintro (i|e)
      · exact con _ _
      · exact (con _ _).trans (bridge e false)
    exact fun k l _ _ => (eq k).symm.trans (eq l)
  obtain ⟨t,ng⟩ := Classical.not_forall.mp g
  rcases good t with h|⟨k,h⟩|⟨i,a⟩
  · exact (ng h).elim
  · intro l j hl hj
    rw [h l (hl t),h j (hj t)]
  have near : ∀ k, Shared F k → Shared F (.inl i) → (P (.inl i) ↔ P k) := by
    rintro (j|e) hk hi
    · rw [a.2.1 _ (hk t)]
    obtain ⟨b,rfl⟩ := a.2.2 _ (hk t)
    exact step e b hi hk
  intro k l hk hl
  by_cases eq : k = l
  · rw [eq]
  have mid : Shared F (.inl i) := by
    cases k with
    | inl j => exact (a.2.1 _ (hk t)) ▸ hk
    | inr e =>
      cases l with
      | inl j => exact (a.2.1 _ (hl t)) ▸ hl
      | inr f =>
        exact fun u => (good u).middle (a.2.2 _ (hk t)) (a.2.2 _ (hl t))
          (fun z => eq (congrArg Sum.inr z)) (hk u) (hl u)
  exact (near k hk mid).symm.trans (near l hl mid)

end Skeleton
end StableBifiniteness

end

/-! ## StableBifiniteness.Network -/
noncomputable section
/-! Joining diagrams at equal-labelled ports.
The support hypotheses pass from the skeleton and its cells to the entire diagram. -/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} {S : Skeleton}

structure Network (S : Skeleton) (D : Type u) where
  cell : S.K → Diagram D
  point : ∀ e b, (cell (.inl (S.node e b))).V
  tip : ∀ e : S.E, Bool → (cell (.inr e)).V

namespace Network

variable (N : Network S D)
abbrev V := Σ k, (N.cell k).V
abbrev At (k : S.K) := (N.cell k).V
abbrev Systems := ∀ k, N.At k → D
abbrev Charts [PartialOrder D] := ∀ k, Atlas (N.cell k)

def restrict (U : Set N.V) (k : S.K) : Set (N.At k) := Sigma.mk k ⁻¹' U
def hit (U : Set N.V) : Set S.K := {k | (N.restrict U k).Nonempty}
def flat (x : N.Systems) (v : N.V) := x v.1 v.2
def part (z : N.V → D) (k : S.K) (v : N.At k) := z ⟨k,v⟩

def Match (x : N.Systems) := ∀ e b, x (.inl (S.node e b)) (N.point e b) =
    x (.inr e) (N.tip e b)

def whole : Diagram D where
  V := N.V
  fin := by
    let := Fintype.ofFinite S.I
    let := Fintype.ofFinite S.E
    let : ∀ k : S.K, Fintype (N.At k) := fun _ => Fintype.ofFinite _
    exact inferInstanceAs (Finite (Σ k, N.At k))
  w := N.flat (fun k => (N.cell k).w)
  sat := fun z => (∀ k, (N.cell k).sat (N.part z k)) ∧ N.Match (N.part z)

def Ends (U : Set N.V) := ∀ e b, Sum.inl (S.node e b) ∈ N.hit U →
    Sum.inr e ∈ N.hit U → N.point e b ∈ N.restrict U (.inl (S.node e b)) ∧
      N.tip e b ∈ N.restrict U (.inr e)

variable [PartialOrder D] (A : N.Charts)

structure Allowed (U : Set N.V) : Prop where
  local_ok : ∀ k, (A k).ok (N.restrict U k)
  shape : S.Shape (N.hit U)
  ends : N.Ends U

inductive Edge (p : D) : N.V → N.V → D → Prop where
  | cell {k i j d} : (A k).edge i j d → Edge p ⟨k,i⟩ ⟨k,j⟩ d
  | forward (e b) : Edge p ⟨_,N.point e b⟩ ⟨_,N.tip e b⟩ p
  | reverse (e b) : Edge p ⟨_,N.tip e b⟩ ⟨_,N.point e b⟩ p

omit [PartialOrder D] in
theorem both_touch {U W : Set N.V} (h : Touch U W) : Touch (N.hit U) (N.hit W) := by
  obtain ⟨⟨k,x⟩,u,v⟩ := h
  exact ⟨k,⟨x,u⟩,x,v⟩

theorem touch_inside {U W : Set N.V} (hu : N.Allowed A U) (hw : N.Allowed A W)
    (h : Touch U W) (k : S.K) (u : k ∈ N.hit U) (w : k ∈ N.hit W) :
    Touch (N.restrict U k) (N.restrict W k) := by
  let F : Bool → Set S.K := fun b => if b then N.hit U else N.hit W
  have g : ∀ b, S.Shape (F b) := by rintro (_|_); exact hw.shape; exact hu.shape
  let P := fun i => Touch (N.restrict U i) (N.restrict W i)
  have step : ∀ e b, Shared F (.inl (S.node e b)) → Shared F (.inr e) →
      (P (.inl (S.node e b)) ↔ P (.inr e)) := by
    intro e b hi he
    obtain ⟨x,y⟩ := hu.ends e b (hi true) (he true)
    obtain ⟨z,t⟩ := hw.ends e b (hi false) (he false)
    exact ⟨fun _ => ⟨_,y,t⟩,fun _ => ⟨_,x,z⟩⟩
  obtain ⟨⟨i,x⟩,hx,hy⟩ := h
  have hi : Shared F i := by rintro (_|_); exact ⟨x,hy⟩; exact ⟨x,hx⟩
  have hk : Shared F k := by rintro (_|_); exact w; exact u
  exact (S.connected F g P step i k hi hk).mp ⟨x,hx,hy⟩

theorem helly : Helly (N.Allowed A) := by
  intro ι F good p
  obtain ⟨k,hk⟩ := S.helly (fun t => N.hit (F t)) (fun t => (good t).shape)
    (fun s t => N.both_touch (p s t))
  obtain ⟨x,hx⟩ := (A k).helly (fun t => N.restrict (F t) k)
    (fun t => (good t).local_ok k)
    (fun s t => N.touch_inside A (good s) (good t) (p s t) k (hk s) (hk t))
  exact ⟨⟨k,x⟩,hx⟩

theorem connected (p : D) : Connected (N.Allowed A) (N.Edge A p) := by
  intro ι F good P step
  let G := fun t => N.hit (F t)
  let Q := fun k => ∃ x : N.At k, Shared F ⟨k,x⟩ ∧ P ⟨k,x⟩
  have within : ∀ k (x : N.At k), Shared F ⟨k,x⟩ → (P ⟨k,x⟩ ↔ Q k) := by
    intro k x hx
    refine ⟨fun h => ⟨x,hx,h⟩,?_⟩
    rintro ⟨y,hy,h⟩
    exact ((A k).conn (fun t => N.restrict (F t) k) (fun t => (good t).local_ok k)
      (fun i => P ⟨k,i⟩) (fun _ _ _ e => step _ _ _ (.cell e)) y x hy hx).mp h
  have bridge : ∀ e b, Shared G (.inl (S.node e b)) → Shared G (.inr e) →
      (Q (.inl (S.node e b)) ↔ Q (.inr e)) := by
    intro e b hi he
    have l : Shared F ⟨_,N.point e b⟩ := fun t => ((good t).ends e b (hi t) (he t)).1
    have r : Shared F ⟨_,N.tip e b⟩ := fun t => ((good t).ends e b (hi t) (he t)).2
    exact (within _ _ l).symm.trans ((step _ _ _ (.forward e b) l r).trans (within _ _ r))
  rintro ⟨i,x⟩ ⟨j,y⟩ hx hy
  have hi : Shared G i := fun t => ⟨x,hx t⟩
  have hj : Shared G j := fun t => ⟨y,hy t⟩
  exact (within _ _ hx).trans ((S.connected G (fun t => (good t).shape) Q bridge i j hi hj).trans
    (within _ _ hy).symm)

end Network
end StableBifiniteness

end

/-! ## StableBifiniteness.Joining -/
noncomputable section
/-! Turning local oriented cuts into cuts on the entire network. -/
universe u
namespace StableBifiniteness.Network
open Set
variable {D : Type u} {S : Skeleton} (N : Network S D)

structure Level (p : D) : Prop where
  left : ∀ e b, (N.cell (.inl (S.node e b))).w (N.point e b) = p
  right : ∀ e b, (N.cell (.inr e)).w (N.tip e b) = p

variable [PartialOrder D] (A : N.Charts)

def Extends : Prop :=
  ∀ k (U : Set (N.At k)), (A k).ok U → U.Nonempty →
    ∀ z, Supported (N.cell k) U z →
    ∃ W, N.Allowed A W ∧ N.restrict W k = U ∧
      ∃ s, Supported N.whole W s ∧ N.part s k = z

theorem allowed_empty : N.Allowed A ∅ := by
  refine ⟨fun k => (A k).empty,Or.inr (Or.inl ⟨.inl S.root,?_⟩),?_⟩
  · rintro j ⟨i,h⟩
    exact h.elim
  · rintro _ _ ⟨i,h⟩
    exact h.elim

theorem allowed_all : N.Allowed A univ := by
  refine ⟨fun k => (A k).all,Or.inl ?_,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  rintro (i|e)
  · obtain ⟨e,b,rfl⟩ := S.meets i
    exact ⟨N.point e b,trivial⟩
  · exact ⟨N.tip e false,trivial⟩

include A in
theorem labels_bound {x : N.V → D} (hx : N.whole.sat x) : x ≤ N.whole.w := by
  rintro ⟨k,v⟩
  exact (A k).bound (hx.1 k) v

def atlas {p : D} (lev : N.Level p) (ext : N.Extends A) : Atlas N.whole where
  ok := N.Allowed A
  empty := N.allowed_empty A
  all := N.allowed_all A
  helly := @helly D S N _ A
  edge := N.Edge A p
  symm := by
    intro i j d e
    cases e with
    | @cell k _ _ _ h => exact .cell ((A k).symm h)
    | forward e b => exact .reverse e b
    | reverse e b => exact .forward e b
  below := by
    intro i j d h
    cases h with
    | @cell k _ _ _ h => exact (A k).below h
    | forward e b => exact (lev.right e b).ge
    | reverse e b => exact (lev.left e b).ge
  top := ⟨fun k => (A k).top,fun e b => (lev.left e b).trans (lev.right e b).symm⟩
  bound := fun hx => N.labels_bound A hx
  valid := by
    intro z hz i j d h x xd
    cases h with
    | @cell k _ _ _ h => exact (A k).valid (hz.1 k) h x xd
    | forward e b => exact iff_of_eq (congrArg (fun t => x ≤ t) (hz.2 e b))
    | reverse e b => exact iff_of_eq (congrArg (fun t => x ≤ t) (hz.2 e b).symm)
  solve := by
    intro z hz h
    refine ⟨fun k => (A k).solve (fun i => hz ⟨k,i⟩)
      (fun _ _ _ e => h _ _ _ (.cell e)),?_⟩
    intro e b
    have x : z ⟨_,N.point e b⟩ ≤ p := (hz _).trans (lev.left e b).le
    have y : z ⟨_,N.tip e b⟩ ≤ p := (hz _).trans (lev.right e b).le
    exact le_antisymm ((h _ _ _ (.forward e b) _ x).mp le_rfl)
      ((h _ _ _ (.forward e b) _ y).mpr le_rfl)
  tight := by
    intro i j d h
    cases h with
    | forward e b => exact Or.inl (lev.right e b).symm
    | reverse e b => exact Or.inl (lev.left e b).symm
    | @cell k i j d h =>
      rcases (A k).tight h with eq|⟨U,ok,ni,hj,x,hx,eq⟩
      · exact Or.inl eq
      obtain ⟨W,ow,r,y,hy,m⟩ := ext k U ok ⟨j,hj⟩ x hx
      have no : i ∉ N.restrict W k := r.symm ▸ ni
      have yes : j ∈ N.restrict W k := r.symm ▸ hj
      exact Or.inr ⟨W,ow,no,yes,y,hy,(congrFun m j).trans eq⟩
  conn := @connected D S N _ A p

end StableBifiniteness.Network

end

/-! ## StableBifiniteness.Ports -/
noncomputable section
/-! The common restriction at all ports of a cell. -/
universe u v
namespace StableBifiniteness
open Set

theorem replace_one {I : Type} {Y : I → Type v} (P : ∀ i, Y i → Prop)
    (d : ∀ i, ∃ y, P i y) (i : I) {y : Y i} (h : P i y) :
    ∃ f : ∀ j, Y j, (∀ j, P j (f j)) ∧ f i = y := by
  classical
  choose g hg using d
  refine ⟨Function.update g i y,?_,Function.update_self ..⟩
  intro j
  by_cases e : j = i
  · subst j
    rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact hg j

theorem replace_two {I : Type} {Y : I → Type v} (P : ∀ i, Y i → Prop)
    (d : ∀ i, ∃ y, P i y) (i j : I) (ne : i ≠ j)
    {x : Y i} {y : Y j} (h : P i x) (k : P j y) :
    ∃ f : ∀ j, Y j, (∀ j, P j (f j)) ∧ f i = x ∧ f j = y := by
  classical
  obtain ⟨g,hg,r⟩ := replace_one P d i h
  refine ⟨Function.update g j y,?_,(Function.update_of_ne ne _ _).trans r,Function.update_self ..⟩
  intro l
  by_cases e : l = j
  · subst l
    rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact hg l

namespace Network
variable {D : Type u} {S : Skeleton} (N : Network S D)

abbrev Piece (i : S.I) := N.cell (.inl i)
abbrev Cord (e : S.E) := N.cell (.inr e)
abbrev Pieces := ∀ i, (N.Piece i).V → D
abbrev Cords := ∀ e, (N.Cord e).V → D
abbrev Areas := ∀ i, Set (N.Piece i).V
abbrev Zones := ∀ e, Set (N.Cord e).V

inductive Boundary : (i : S.I) → (N.Piece i).V → Prop where
  | here (e b) : Boundary (S.node e b) (N.point e b)

theorem boundary (i : S.I) : ∃ v, N.Boundary i v := by
  obtain ⟨e,b,rfl⟩ := S.meets i
  exact ⟨_,.here e b⟩

def Mask (P : N.Areas) (C : N.Zones) : Set N.V
  | ⟨.inl i,v⟩ => v ∈ P i
  | ⟨.inr e,v⟩ => v ∈ C e

def list (s : N.Pieces) (z : N.Cords) : N.V → D
  | ⟨.inl i,v⟩ => s i v
  | ⟨.inr e,v⟩ => z e v

def Ordered (C : N.Zones) (s : N.Pieces) (e : S.E) (z : (N.Cord e).V → D) : Prop :=
  Supported (N.Cord e) (C e) z ∧ ∀ b, s (S.node e b) (N.point e b) = z (N.tip e b)

theorem supported {P : N.Areas} {C : N.Zones} {s : N.Pieces} {z : N.Cords}
    (hs : ∀ i, Supported (N.Piece i) (P i) (s i)) (hz : ∀ e, N.Ordered C s e (z e)) :
    Supported N.whole (N.Mask P C) (N.list s z) := by
  refine ⟨⟨?_,fun e => (hz e).2⟩,?_⟩
  · rintro (i|e)
    · exact (hs i).1
    · exact (hz e).1.1
  rintro ⟨i|e,v⟩
  · exact (hs i).2 v
  · exact (hz e).1.2 v

variable [PartialOrder D] [Cpo D] {p o d : D}

def Hue (o d : D) (i : S.I) (s : (N.Piece i).V → D) :=
  ∀ v, N.Boundary i v → (s v ⊓ₛ o) = d

structure Assembly (p o : D) : Prop extends N.Level p where
  op : o ≤ p
  uniform : ∀ i s, (N.Piece i).sat s → ∀ v, N.Boundary i v → N.Hue o (s v ⊓ₛ o) i s
  pin : ∀ i v, N.Boundary i v → ∀ x, x ≤ p → ∃ s, (N.Piece i).sat s ∧ s v = x
  equal : ∀ e s, (N.Cord e).sat s → ∀ b,
    (s (N.tip e b) ⊓ₛ o) = (s (N.tip e false) ⊓ₛ o)
  fill : ∀ e (x : Bool → D), (∀ b, x b ≤ p) → (x false ⊓ₛ o) = (x true ⊓ₛ o) →
    ∃ z, (N.Cord e).sat z ∧ ∀ b, z (N.tip e b) = x b

def Painted (o d : D) (P : N.Areas) (i : S.I) (s : (N.Piece i).V → D) :=
  Supported (N.Piece i) (P i) s ∧ N.Hue o d i s

variable {N} (B : N.Assembly p o)

omit [PartialOrder D] [Cpo D] in
theorem Level.boundary {i : S.I} {v : (N.Piece i).V} (l : N.Level p) (h : N.Boundary i v) :
    (N.Piece i).w v = p := by
  cases h with
  | here e b => exact l.left e b

namespace Assembly
include B

theorem hue_top (i : S.I) : N.Hue o o i (N.Piece i).w := by
  intro v h
  rw [B.toLevel.boundary h,Cpo.m.cap_right B.op]

theorem default_piece (A : N.Charts) (P : N.Areas) (i : S.I)
    (ho : d ≤ o) (h : d ≠ o → P i = univ) : ∃ z, N.Painted o d P i z := by
  by_cases eq : d = o
  · subst d
    exact ⟨_,⟨(A _).top,fun _ _ => rfl⟩,B.hue_top i⟩
  obtain ⟨v,hv⟩ := N.boundary i
  obtain ⟨s,hs,e⟩ := B.pin i v hv d (ho.trans B.op)
  have g := B.uniform i s hs v hv
  rw [e,Cpo.m.cap_left ho] at g
  exact ⟨s,⟨hs,fun x n => (n ((h eq).symm ▸ Set.mem_univ x)).elim⟩,g⟩

theorem connect (A : N.Charts) (P : N.Areas) (C : N.Zones) {s : N.Pieces}
    (hs : ∀ i, N.Painted o d P i (s i)) (e : S.E)
    (full : ∀ b, N.point e b ∈ P (S.node e b) → C e = univ) :
    ∃ z, N.Ordered C s e z := by
  by_cases all : C e = univ
  · let x := fun b => s (S.node e b) (N.point e b)
    have l : ∀ b, x b ≤ p := fun b =>
      ((A _).bound (hs _).1.1 (N.point e b)).trans (B.left e b).le
    have col : ∀ b, (x b ⊓ₛ o) = d := fun b => (hs _).2 _ (.here e b)
    obtain ⟨z,hz,r⟩ := B.fill e x l ((col false).trans (col true).symm)
    exact ⟨z,⟨hz,fun i n => (n (all.symm ▸ Set.mem_univ i)).elim⟩,fun b => (r b).symm⟩
  refine ⟨(N.Cord e).w,⟨(A _).top,fun _ _ => rfl⟩,?_⟩
  intro b
  exact ((hs _).1.2 _ (fun h => all (full b h))).trans
    ((B.left e b).trans (B.right e b).symm)

end Assembly
end Network
end StableBifiniteness

end

/-! ## StableBifiniteness.PieceExtension -/
noncomputable section
/-! Extending a cut inside a piece of the network. -/
open Classical
universe u
namespace StableBifiniteness
open Set

theorem Skeleton.node_inj {S : Skeleton} {e : S.E} {b c : Bool}
    (h : S.node e b = S.node e c) : b = c :=
  (S.color e b).symm.trans ((congrArg S.shade h).trans (S.color e c))

namespace Network
variable {D : Type u} {S : Skeleton} {N : Network S D}
    [PartialOrder D] [Cpo D] {p o d : D} (B : N.Assembly p o) (A : N.Charts)

def Reaches (N : Network S D) (P : N.Areas) (e : S.E) :=
  ∃ b, N.point e b ∈ P (S.node e b)

def adjacent (N : Network S D) (P : N.Areas) : N.Zones :=
  fun e => if N.Reaches P e then univ else ∅

omit [PartialOrder D] [Cpo D] in
theorem adjacent_all {P : N.Areas} {e : S.E} (h : N.Reaches P e) :
    N.adjacent P e = univ := ite_eq_left h

omit [PartialOrder D] [Cpo D] in
theorem adjacent_hit {P : N.Areas} {e : S.E} :
    (N.adjacent P e).Nonempty ↔ N.Reaches P e := by
  constructor
  · intro h
    by_contra n
    rw [adjacent,ite_eq_right n] at h
    exact Set.not_nonempty_empty h
  intro h
  rw [adjacent_all h]
  exact ⟨N.tip e false,trivial⟩

omit [Cpo D] in
theorem piece_area {P : N.Areas} (ok : ∀ i, (A (.inl i)).ok (P i)) (i : S.I)
    (hi : (P i).Nonempty)
    (g : (∀ j v, N.Boundary j v → v ∈ P j) ∨
      (∀ j, (P j).Nonempty → j = i)) :
    N.Allowed A (N.Mask P (N.adjacent P)) := by
  have near : ∀ e, Sum.inr e ∈ N.hit (N.Mask P (N.adjacent P)) ↔ N.Reaches P e :=
    fun _ => adjacent_hit
  constructor
  · rintro (j|e)
    · exact ok j
    · change (A (.inr e)).ok (N.adjacent P e)
      unfold adjacent
      split
      · exact (A _).all
      · exact (A _).empty
  · rcases g with all|only
    · left
      rintro (j|e)
      · obtain ⟨v,hv⟩ := N.boundary j
        exact ⟨v,all _ v hv⟩
      · exact (near e).mpr ⟨false,all _ _ (.here e false)⟩
    right; right
    refine ⟨i,hi,only,?_⟩
    intro e he
    obtain ⟨b,hb⟩ := (near e).mp he
    exact ⟨b,only _ ⟨_,hb⟩⟩
  intro e b h hb
  have l := (near e).mp hb
  refine ⟨?_,show N.tip e b ∈ N.adjacent P e from (adjacent_all l).symm ▸ Set.mem_univ _⟩
  rcases g with all|only
  · exact all _ _ (.here e b)
  obtain ⟨c,hc⟩ := l
  have bc := Skeleton.node_inj ((only _ h).trans (only _ ⟨_,hc⟩).symm)
  subst c
  exact hc

def LiftArea (N : Network S D) (A : N.Charts) (k : S.K) (U : Set (N.At k))
    (z : N.At k → D) :=
  ∃ W, N.Allowed A W ∧ N.restrict W k = U ∧
    ∃ s, Supported N.whole W s ∧ N.part s k = z

namespace Assembly
include B

theorem piece (i : S.I) (U : Set (N.Piece i).V) (ok : (A (.inl i)).ok U)
    (ne : U.Nonempty) (x : (N.Piece i).V → D) (hx : Supported (N.Piece i) U x) :
    N.LiftArea A (.inl i) U x := by
  obtain ⟨v,hv⟩ := N.boundary i
  let d := x v ⊓ₛ o
  have xd : d ≤ o := Cpo.m.r (((A _).bound hx.1 v).trans (B.toLevel.boundary hv).le) B.op
  have hue : N.Hue o d i x := B.uniform _ x hx.1 v hv
  let full := ∀ v, N.Boundary i v → v ∈ U
  have df : d ≠ o → full := by
    intro n w hw
    by_contra nw
    have e := hue _ hw
    rw [hx.2 _ nw,B.toLevel.boundary hw,Cpo.m.cap_right B.op] at e
    exact n e.symm
  let P : N.Areas := Function.update (fun j => if full then (univ : Set (N.Piece j).V) else ∅) i U
  have pi : P i = U := Function.update_self ..
  have other : ∀ j, j ≠ i → P j = (if full then univ else ∅) :=
    fun j h => Function.update_of_ne h _ _
  have only : ¬ full → ∀ j, (P j).Nonempty → j = i := by
    intro h j l
    by_contra n
    rw [other j n,ite_eq_right h] at l
    exact Set.not_nonempty_empty l
  have all : full → ∀ j v, N.Boundary j v → v ∈ P j := by
    intro h j w hw
    by_cases eq : j = i
    · subst j; rw [pi]; exact h w hw
    rw [other _ eq,ite_eq_left h]
    exact trivial
  have op : ∀ j, (A (.inl j)).ok (P j) := by
    intro j
    by_cases eq : j = i
    · subst j; rwa [pi]
    rw [other _ eq]
    split
    · exact (A _).all
    · exact (A _).empty
  have areas := piece_area A op i (pi.symm ▸ ne) ((Classical.em full).imp all only)
  have px : N.Painted o d P i x := ⟨by rwa [pi],hue⟩
  have defP : ∀ j, ∃ s, N.Painted o d P j s := by
    intro j
    by_cases eq : j = i
    · subst j; exact ⟨x,px⟩
    exact B.default_piece A P j xd (fun nd => (other _ eq).trans (ite_eq_left (df nd)))
  obtain ⟨s,hs,si⟩ := replace_one (N.Painted o d P) defP i px
  choose z hz using fun e => B.connect A P (N.adjacent P) hs e
    (fun b h => adjacent_all ⟨b,h⟩)
  exact ⟨_,areas,pi,N.list s z,N.supported (fun i => (hs i).1) hz,si⟩

end Assembly
end Network
end StableBifiniteness

end

/-! ## StableBifiniteness.CordExtension -/
noncomputable section
/-! Extending a cut inside a connector. -/
open Classical
universe u
namespace StableBifiniteness.Network
open Set
variable {D : Type u} {S : Skeleton} {N : Network S D}
    [PartialOrder D] [Cpo D] {p o d : D} (B : N.Assembly p o) (A : N.Charts)

omit [Cpo D] in
theorem cord_area {P : N.Areas} {C : N.Zones} (e : S.E)
    (ok : (A (.inr e)).ok (C e)) (ne : (C e).Nonempty)
    (other : ∀ f, f ≠ e → C f = N.adjacent P f)
    (fc : ∀ i, P i = ∅ ∨ P i = univ)
    (endpts : ∀ b, (P (S.node e b)).Nonempty ↔ N.tip e b ∈ C e)
    (shape : (∀ i, P i = univ) ∨
      ((∀ i j, (P i).Nonempty → (P j).Nonempty → i = j) ∧
        (∀ i, (P i).Nonempty → S.Adj i e))) :
    N.Allowed A (N.Mask P C) := by
  have full : ∀ i, (P i).Nonempty → P i = univ := by
    intro i hi
    rcases fc i with q|q
    · exact (Set.not_nonempty_empty (q ▸ hi)).elim
    · exact q
  have near : ∀ f, f ≠ e → (Sum.inr f ∈ N.hit (N.Mask P C) ↔ N.Reaches P f) := by
    intro f n
    change (C f).Nonempty ↔ _
    rw [other _ n,adjacent_hit]
  constructor
  · rintro (i|f)
    · change (A (.inl i)).ok (P i)
      rcases fc i with h|h
      · rw [h]; exact (A _).empty
      · rw [h]; exact (A _).all
    by_cases eq : f = e
    · subst f; exact ok
    change (A (.inr f)).ok (C f)
    rw [other _ eq,adjacent]
    split
    · exact (A _).all
    · exact (A _).empty
  · rcases shape with all|⟨one,adj⟩
    · left
      rintro (i|f)
      · obtain ⟨v,_⟩ := N.boundary i
        exact ⟨v,show v ∈ P i from (all i).symm ▸ Set.mem_univ v⟩
      by_cases eq : f = e
      · subst f; exact ne
      exact (near _ eq).mpr ⟨false,(all _).symm ▸ Set.mem_univ _⟩
    right
    by_cases ex : ∃ i, (P i).Nonempty
    · obtain ⟨i,hi⟩ := ex
      right
      refine ⟨i,hi,fun j hj => one j i hj hi,?_⟩
      intro f hf
      by_cases eq : f = e
      · subst f; exact adj _ hi
      obtain ⟨b,hb⟩ := (near _ eq).mp hf
      exact ⟨b,one _ _ ⟨_,hb⟩ hi⟩
    left
    refine ⟨.inr e,?_⟩
    rintro (i|f) hi
    · exact (ex ⟨_,hi⟩).elim
    by_cases eq : f = e
    · rw [eq]
    obtain ⟨b,hb⟩ := (near _ eq).mp hi
    exact (ex ⟨_,_,hb⟩).elim
  intro f b h hf
  have pk : N.point f b ∈ P (S.node f b) := (full _ h).symm ▸ Set.mem_univ _
  refine ⟨pk,?_⟩
  by_cases eq : f = e
  · subst f; exact (endpts b).mp h
  change N.tip f b ∈ C f
  rw [other _ eq,adjacent_all ((near _ eq).mp hf)]
  exact trivial

namespace Assembly
include B

theorem cord (e : S.E) (U : Set (N.Cord e).V) (ok : (A (.inr e)).ok U)
    (ne : U.Nonempty) (x : (N.Cord e).V → D) (hx : Supported (N.Cord e) U x) :
    N.LiftArea A (.inr e) U x := by
  let d := x (N.tip e false) ⊓ₛ o
  have xb : ∀ b, x (N.tip e b) ≤ p :=
    fun b => ((A _).bound hx.1 _).trans (B.right e b).le
  have xd : d ≤ o := Cpo.m.r (xb false) B.op
  let full := ∀ b, N.tip e b ∈ U
  have df : d ≠ o → full := by
    intro n b
    by_contra nb
    have h := B.equal e x hx.1 b
    rw [hx.2 _ nb,B.right,Cpo.m.cap_right B.op] at h
    exact n h.symm
  let mark := fun i => full ∨ ∃ b, S.node e b = i ∧ N.tip e b ∈ U
  let P : N.Areas := fun i => if mark i then univ else ∅
  let C : N.Zones := Function.update (N.adjacent P) e U
  have ce : C e = U := Function.update_self ..
  have other : ∀ f, f ≠ e → C f = N.adjacent P f := fun _ h => Function.update_of_ne h _ _
  have pif : ∀ i, (P i).Nonempty ↔ mark i := by
    intro i
    obtain ⟨v,_⟩ := N.boundary i
    by_cases h : mark i
    · exact ⟨fun _ => h,fun _ => ⟨v,(show P i = univ from ite_eq_left h).symm ▸ Set.mem_univ _⟩⟩
    rw [show P i = ∅ from ite_eq_right h]
    exact iff_of_false Set.not_nonempty_empty h
  have me : ∀ b, mark (S.node e b) ↔ N.tip e b ∈ U := by
    intro b
    refine ⟨?_,fun hb => Or.inr ⟨b,rfl,hb⟩⟩
    rintro (h|⟨c,eq,hc⟩)
    · exact h b
    exact Skeleton.node_inj eq ▸ hc
  have allow : N.Allowed A (N.Mask P C) := by
    apply cord_area A e (ce.symm ▸ ok) (ce.symm ▸ ne) other
    · intro i
      by_cases h : mark i
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (ite_eq_right h)
    · intro b; rw [ce,pif,me]
    by_cases h : full
    · exact Or.inl fun _ => ite_eq_left (Or.inl h)
    have marked : ∀ i, (P i).Nonempty → ∃ b, S.node e b = i ∧ N.tip e b ∈ U :=
      fun i g => ((pif i).mp g).resolve_left h
    right
    refine ⟨?_,fun i hi => (marked i hi).imp fun _ x => x.1⟩
    intro i j hi hj
    obtain ⟨b,rfl,hb⟩ := marked i hi
    obtain ⟨c,rfl,hc⟩ := marked j hj
    cases b <;> cases c
    · rfl
    · exact (h (by rintro (_|_); exact hb; exact hc)).elim
    · exact (h (by rintro (_|_); exact hc; exact hb)).elim
    · rfl
  have defP : ∀ i, ∃ s, N.Painted o d P i s :=
    fun i => B.default_piece A P i xd (fun h => ite_eq_left (Or.inl (df h)))
  have endP : ∀ b, ∃ s, N.Painted o d P (S.node e b) s ∧
      s (N.point e b) = x (N.tip e b) := by
    intro b
    by_cases h : mark (S.node e b)
    · obtain ⟨s,hs,r⟩ := B.pin _ _ (.here e b) _ (xb b)
      have g := B.uniform _ s hs _ (.here e b)
      rw [r,B.equal _ _ hx.1 b] at g
      have pe : P (S.node e b) = univ := ite_eq_left h
      exact ⟨s,⟨⟨hs,fun v n => (n (pe.symm ▸ Set.mem_univ v)).elim⟩,g⟩,r⟩
    have eq : x (N.tip e b) = p :=
      (hx.2 _ (fun w => h ((me b).mpr w))).trans (B.right e b)
    have col : o = d := by
      have g := B.equal _ _ hx.1 b
      rwa [eq,Cpo.m.cap_right B.op] at g
    exact ⟨_,⟨⟨(A _).top,fun _ _ => rfl⟩,col ▸ B.hue_top _⟩,(B.left e b).trans eq.symm⟩
  obtain ⟨s₀,h₀,r₀⟩ := endP false
  obtain ⟨s₁,h₁,r₁⟩ := endP true
  obtain ⟨s,hs,e₀,e₁⟩ := replace_two (N.Painted o d P) defP _ _ (S.apart e) h₀ h₁
  have xs : N.Ordered C s e x := by
    refine ⟨by rwa [ce],?_⟩
    rintro (_|_)
    · rw [e₀,r₀]
    · rw [e₁,r₁]
  have defC : ∀ f, ∃ z, N.Ordered C s f z := by
    intro f
    by_cases eq : f = e
    · subst f; exact ⟨x,xs⟩
    exact B.connect A P C hs f (fun b h => (other _ eq).trans (adjacent_all ⟨b,h⟩))
  obtain ⟨z,hz,ze⟩ := replace_one (N.Ordered C s) defC e xs
  exact ⟨_,allow,ce,N.list s z,N.supported (fun i => (hs i).1) hz,ze⟩

theorem extension : N.Extends A := by
  rintro (i|e)
  · exact B.piece A i
  · exact B.cord A e

def charts (B : N.Assembly p o) (A : N.Charts) : Atlas N.whole :=
  N.atlas A B.toLevel (B.extension A)

end Assembly
end StableBifiniteness.Network

end

/-! ## StableBifiniteness.TreeAtlas -/
noncomputable section
/-! A tree atlas, by adjoining the two sides of a cut. -/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {B : Set D}
  {X Y : Diagram D} {a : X.V} {b : Y.V} {e : D}

theorem Tree.continue_section (t : Tree Cpo.m Cpo.zero B Y) (L : Atlas X) (R : Atlas Y)
    (l : e ≤ X.w a) (r : e ≤ Y.w b)
    {U : Set X.V} {s : X.V → D} (hs : Supported X U s) :
    ∃ W, R.ok W ∧ (W.Nonempty → a ∈ U ∧ b ∈ W) ∧
      ∃ v, Supported Y W v ∧ (s a ⊓ₛ e) = (v b ⊓ₛ e) := by
  by_cases h : a ∈ U
  · have x := Cpo.m.r (L.bound hs.1 a) l
    obtain ⟨v,hv,_⟩ := t.spread b (Cpo.bot _) (x.trans r)
    refine ⟨univ,R.all,fun _ => ⟨h,trivial⟩,v,⟨hv.sat,fun _ n => (n trivial).elim⟩,?_⟩
    rw [hv.at_root,Cpo.m.cap_left x]
  exact ⟨∅,R.empty,fun ⟨_,he⟩ => he.elim,Y.w,⟨t.top,fun _ _ => rfl⟩,by
    rw [hs.2 a h,Cpo.m.cap_right l,Cpo.m.cap_right r]⟩

namespace Atlas
variable (L : Atlas X) (R : Atlas Y)
  (tx : Tree Cpo.m Cpo.zero B X) (ty : Tree Cpo.m Cpo.zero B Y)
  (l : e ≤ X.w a) (r : e ≤ Y.w b)

def combine (U : Set X.V) (W : Set Y.V) : Set (X.V ⊕ Y.V) :=
  Sum.elim U W

include tx ty l r in
theorem tight_glue {i j : X.V ⊕ Y.V} {d : D} (h : gluedEdge L R a b e i j d) :
    let Z := glue Cpo.m X Y a b e
    d = Z.w j ∨ ∃ A, joined L R a b A ∧ i ∉ A ∧ j ∈ A ∧
      ∃ z, Supported Z A z ∧ z j = d := by
  cases h with
  | left h =>
    rcases L.tight h with h|⟨U,ou,nu,hj,s,hs,eq⟩
    · exact Or.inl h
    obtain ⟨W,ow,hw,v,hv,m⟩ := ty.continue_section L R l r hs
    refine Or.inr ⟨combine U W,⟨ou,ow,fun _ h => hw h⟩,nu,hj,
      Sum.elim s v,⟨⟨hs.1,hv.1,m⟩,?_⟩,eq⟩
    rintro (i|j)
    · exact hs.2 _
    · exact hv.2 _
  | right h =>
    rcases R.tight h with h|⟨U,ou,nu,hj,s,hs,eq⟩
    · exact Or.inl h
    obtain ⟨W,ow,hw,v,hv,m⟩ := tx.continue_section R L r l hs
    refine Or.inr ⟨combine W U,⟨ow,ou,fun h _ => ⟨(hw h).2,(hw h).1⟩⟩,nu,hj,
      Sum.elim v s,⟨⟨hv.1,hs.1,m.symm⟩,?_⟩,eq⟩
    rintro (i|j)
    · exact hv.2 _
    · exact hs.2 _
  | cross =>
    obtain ⟨s,hs,_⟩ := ty.spread b (Cpo.bot _) r
    have m : (X.w a ⊓ₛ e) = (s b ⊓ₛ e) := by rw [hs.at_root,Cpo.m.cap_right l,Cpo.m.cap_left le_rfl]
    refine Or.inr ⟨combine (∅ : Set X.V) (univ : Set Y.V),
      ⟨L.empty,R.all,fun ⟨_,h⟩ _ => h.elim⟩,fun h => h,trivial,
      Sum.elim X.w s,⟨⟨tx.top,hs.sat,m⟩,?_⟩,hs.at_root⟩
    rintro (i|j) h
    · rfl
    · exact (h trivial).elim
  | back =>
    obtain ⟨s,hs,_⟩ := tx.spread a (Cpo.bot _) l
    have m : (s a ⊓ₛ e) = (Y.w b ⊓ₛ e) := by rw [hs.at_root,Cpo.m.cap_right r,Cpo.m.cap_left le_rfl]
    refine Or.inr ⟨combine (univ : Set X.V) (∅ : Set Y.V),
      ⟨L.all,R.empty,fun _ ⟨_,h⟩ => h.elim⟩,fun h => h,trivial,
      Sum.elim s Y.w,⟨⟨hs.sat,ty.top,m⟩,?_⟩,hs.at_root⟩
    rintro (i|j) h
    · exact (h trivial).elim
    · rfl

def join (tx : Tree Cpo.m Cpo.zero B X) (ty : Tree Cpo.m Cpo.zero B Y)
    (l : e ≤ X.w a) (r : e ≤ Y.w b) : Atlas (glue Cpo.m X Y a b e) where
  ok := joined L R a b
  empty := ⟨L.empty,R.empty,fun ⟨_,h⟩ _ => h.elim⟩
  all := ⟨L.all,R.all,fun _ _ => ⟨trivial,trivial⟩⟩
  helly := @helly_joined D _ X Y L R a b
  edge := gluedEdge L R a b e
  symm := by
    intro i j d h
    cases h with
    | left h => exact .left (L.symm h)
    | right h => exact .right (R.symm h)
    | cross => exact .back
    | back => exact .cross
  below := by
    intro i j d h
    cases h with
    | left h => exact L.below h
    | right h => exact R.below h
    | cross => exact r
    | back => exact l
  top := (Tree.link tx ty (Cpo.bot _) l r).top
  bound := fun hz => (Tree.link tx ty (Cpo.bot _) l r).bound hz
  valid := by
    intro z hz i j d h x xd
    cases h with
    | left h => exact L.valid (z := fun i => z (.inl i)) hz.1 h x xd
    | right h => exact R.valid (z := fun i => z (.inr i)) hz.2.1 h x xd
    | cross => exact tx.across ty l r hz xd
    | back => exact (tx.across ty l r hz xd).symm
  solve := by
    intro z hz h
    refine ⟨L.solve (fun i => hz (.inl i)) (fun _ _ _ f => h _ _ _ (.left f)),
      R.solve (fun i => hz (.inr i)) (fun _ _ _ f => h _ _ _ (.right f)),?_⟩
    have a' : z (.inl a) ≤ X.w a := hz _
    have b' : z (.inr b) ≤ Y.w b := hz _
    exact le_antisymm (Cpo.m.lb b' r ((h _ _ _ .cross _ (Cpo.m.r a' l)).mp (Cpo.m.l a' l))
      (Cpo.m.r a' l)) (Cpo.m.lb a' l ((h _ _ _ .back _ (Cpo.m.r b' r)).mp (Cpo.m.l b' r))
      (Cpo.m.r b' r))
  tight := fun h => tight_glue L R tx ty l r h
  conn := @conn_joined D _ X Y L R a b e
end Atlas

theorem Tree.atlas (t : Tree Cpo.m Cpo.zero B X) : Nonempty (Atlas X) := by
  induction t with
  | pt => exact ⟨pointAtlas _⟩
  | link l r _ a b ih jh => exact ⟨ih.some.join jh.some l r a b⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Representation -/
noncomputable section
/-! Exact representation of all sections as the whole stable ideal of h. -/
universe u v
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] {X : Diagram D}
   {Y : Type v} [PartialOrder Y]

structure Presented (X : Diagram D) (h : Y) (read : Y → X.V → D) : Prop where
  small : (Iic h).Finite
  compact : ∀ v ≤ h, Compact v
  sound : ∀ v ≤ h, X.sat (read v)
  onto : ∀ z, X.sat z → ∃ v ≤ h, read v = z
  faithful : ∀ {v w}, v ≤ h → w ≤ h → (v ≤ w ↔ read v ≤ read w)

namespace Atlas
variable [Cpo D] {A : Atlas X} {z : X.V → D} {f h : A.T ⇒ₛ D}

def read (A : Atlas X) (f : A.T ⇒ₛ D) (i : X.V) : D := f (A.facet i)

theorem build (small : ∀ v, (Iic (X.w v)).Finite) (hz : X.sat z) :
    ∃ f : A.T ⇒ₛ D, A.Formula z f := by
  obtain ⟨F,hF⟩ := A.formula_exists small hz
  refine ⟨finiteHom F ?_ ?_,hF⟩
  · intro S U su
    obtain ⟨i,hi⟩ := A.inside U
    obtain ⟨g,l⟩ := (hF S i (su.trans hi) _).mp le_rfl
    exact (hF U i hi _).mpr ⟨g.mono su,l⟩
  · intro S U W x sw uw xs xu
    obtain ⟨i,hi⟩ := A.inside W
    obtain ⟨g,l⟩ := (hF S i (sw.trans hi) _).mp xs
    have u := ((hF U i (uw.trans hi) _).mp xu).1
    refine (hF _ i ((Cpo.m.l sw uw).trans (sw.trans hi)) _).mpr ⟨⟨g.1,?_⟩,l⟩
    intro t n
    by_cases h : t ∈ S.val
    · exact u.2 t (fun k => n ⟨h,k⟩)
    · exact g.2 t h

theorem Formula.read_eq (hz : X.sat z) (hf : A.Formula z f) : A.read f = z := by
  funext i
  exact le_antisymm (((hf _ i le_rfl _).mp le_rfl).2)
    ((hf _ i le_rfl _).mpr ⟨⟨A.bound hz i,fun t n v hv =>
      (A.bound hz i).trans (hv.2 i n).ge⟩,le_rfl⟩)

theorem Formula.below (hf : A.Formula z f) (hh : A.Formula X.w h) : f ≤ h := by
  constructor
  · intro S
    obtain ⟨i,hi⟩ := A.inside S
    have a := ((hf _ i hi _).mp le_rfl).1
    exact (hh S i hi _).mpr ⟨a,a.1⟩
  intro S U x su xu xs
  obtain ⟨i,hi⟩ := A.inside U
  exact (hf _ i (su.trans hi) _).mpr
    ⟨((hh _ i (su.trans hi) _).mp xs).1,((hf _ i hi _).mp xu).2⟩

theorem Formula.overlap (hh : A.Formula X.w h)
    {i j : X.V} {d : D} (e : A.edge i j d) : d ≤ h (A.facet i ⊓ₛ A.facet j) :=
  (hh _ j (show A.facet i ⊓ₛ A.facet j ≤ A.facet j from fun _ ht => ht.2) _).mpr
    ⟨Fits.overlap e,A.below e⟩

theorem Formula.sound (hh : A.Formula X.w h) (fh : f ≤ h) : X.sat (A.read f) := by
  have l : A.read f ≤ X.w := fun i => (fh.1 _).trans (congrFun (hh.read_eq A.top) i).le
  apply A.solve l
  intro i j d e x xd
  have lo : A.facet i ⊓ₛ A.facet j ≤ A.facet i := fun _ k => k.1
  have ro : A.facet i ⊓ₛ A.facet j ≤ A.facet j := fun _ k => k.2
  have xo := xd.trans (hh.overlap e)
  exact ⟨fun a => (fh.2 lo a xo).trans (f.mono ro),
    fun b => (fh.2 ro b xo).trans (f.mono lo)⟩

theorem faithful {g : A.T ⇒ₛ D} (fh : f ≤ h) (gh : g ≤ h) :
    f ≤ g ↔ A.read f ≤ A.read g := by
  refine ⟨fun e _ => e.1 _,fun r => Hom.below fh gh ?_⟩
  intro S
  obtain ⟨i,hi⟩ := A.inside S
  exact gh.2 hi ((f.mono hi).trans (r i)) (fh.1 S)

theorem representation (A : Atlas X) (g : Good D) (k : ∀ i, Compact (X.w i)) :
    ∃ h : A.T ⇒ₛ D, Presented X h A.read := by
  have small := fun i => g.fin _ (k i)
  obtain ⟨h,hh⟩ := build (A := A) small A.top
  refine ⟨h,?_,?_,fun _ => hh.sound,?_,fun l r => faithful l r⟩
  · apply Set.Finite.of_finite_image (f := A.read) _ (by
      intro a ha b hb eq
      exact le_antisymm ((faithful ha hb).mpr eq.le) ((faithful hb ha).mpr eq.ge))
    apply (Set.Finite.pi' small).subset
    rintro _ ⟨v,hv,rfl⟩ i
    exact A.bound (hh.sound hv) i
  · intro v vh
    apply compact_values
    intro S
    obtain ⟨i,hi⟩ := A.inside S
    exact g.fin.below g.alg (k i) ((v.mono hi).trans (A.bound (hh.sound vh) i))
  intro z hz
  obtain ⟨f,hf⟩ := build (A := A) small hz
  exact ⟨f,hf.below hh,hf.read_eq hz⟩

end Atlas
end StableBifiniteness

end

/-! ## StableBifiniteness.Circuit -/
noncomputable section
/-! Three terminals A,B,C. Three ring links and three links to a
central copy of the gate. Each link has its own one-point relay. -/
universe u
namespace StableBifiniteness

inductive Site where
  | outer (i : Port)
  | inner (i : Port)

def Site.place : Site → Option Port
  | .outer i => some i
  | .inner _ => none

inductive Wire where
  | ring (i : Port)
  | arm (i : Port)
  deriving DecidableEq

instance : Fintype Wire :=
  ⟨{.ring .A,.ring .B,.ring .C,.arm .A,.arm .B,.arm .C},by
    rintro (i|i) <;> cases i <;> simp⟩

def Wire.src : Wire → Site
  | .ring i => .outer i
  | .arm .A => .outer .A
  | .arm .B => .outer .B
  | .arm .C => .inner .C

def Wire.dst : Wire → Site
  | .ring i => .outer (cycle i)
  | .arm .A => .inner .A
  | .arm .B => .inner .B
  | .arm .C => .outer .C

def Wire.side (w : Wire) : Bool → Site
  | false => w.src
  | true => w.dst

theorem Wire.distinct (w : Wire) : w.src.place ≠ w.dst.place := by
  rintro h
  cases w with
  | ring i => cases i <;> contradiction
  | arm i => cases i <;> contradiction

namespace Circuit

abbrev Hub := Option Port ⊕ Wire
abbrev Half := Wire × Bool

def index (e : Half) : Bool → Hub
  | false => .inl (e.1.side e.2).place
  | true => .inr e.1

def scheme : Skeleton where
  I := Hub
  E := Half
  fi := inferInstance
  fe := inferInstance
  root := .inl none
  node := index
  apart := by intro e h; contradiction
  shade := Sum.elim (fun _ => false) (fun _ => true)
  bip := by intro e; exact Bool.false_ne_true
  simple := by
    rintro ⟨w,b⟩ ⟨v,c⟩ h k
    have eq : w = v := Sum.inr.inj k
    subst v
    have l : (w.side b).place = (w.side c).place := Sum.inl.inj h
    cases b <;> cases c
    · rfl
    · exact (w.distinct l).elim
    · exact (w.distinct l.symm).elim
    · rfl
  orient := fun _ => rfl
  meets := by
    rintro ((_ | i)|w)
    · exact ⟨(.arm .A,true),false,rfl⟩
    · exact ⟨(.ring i,false),false,rfl⟩
    · exact ⟨(w,false),true,rfl⟩
  linked := by
    intro P h
    have path : ∀ w : Wire, P (.inl w.src.place) ↔ P (.inl w.dst.place) :=
      fun w => (h (w,false)).trans (h (w,true)).symm
    have pt : ∀ v, P (.inl v) ↔ P (.inl none) := by
      rintro (_|i)
      · rfl
      cases i with
      | A => exact path (.arm .A)
      | B => exact path (.arm .B)
      | C => exact (path (.arm .C)).symm
    have f : ∀ v, P v ↔ P (.inl none) := by
      rintro (i|w)
      · exact pt i
      · exact (h (w,false)).symm.trans (pt _)
    exact fun i j => (f i).trans (f j).symm

variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D} (L : Connector G)

def main (G : Gate D) : Hub → Diagram D
  | .inl none => G.X
  | .inl (some _) => single G.p
  | .inr _ => single G.p

def portAt (G : Gate D) : (s : Site) → (main G (.inl s.place)).V
  | .outer _ => ()
  | .inner i => G.site i

def ends (G : Gate D) (e : Half) : (b : Bool) → (main G (index e b)).V
  | false => portAt G (e.1.side e.2)
  | true => ()

def tips (e : Half) (b : Bool) : L.X.V :=
  if e.2 = b then L.l else L.r

def net : Network scheme D where
  cell := Sum.elim (main G) (fun _ => L.X)
  point := ends G
  tip := tips L

theorem trees (k : scheme.K) : SmallTree ((net L).cell k) := by
  rcases k with ((_ | i)|w)|e
  · exact G.tree
  · exact Tree.pt G.small
  · exact Tree.pt G.small
  · exact L.tree

theorem levels : (net L).Level G.p := by
  constructor
  · have f : ∀ s, (main G (.inl (Site.place s))).w (portAt G s) = G.p := by
      rintro (i|i)
      · rfl
      · exact G.label i
    rintro e (_|_)
    · exact f _
    · rfl
  intro e b
  change L.X.w (tips L e b) = _
  unfold tips
  split
  · exact L.wl
  · exact L.wr

def onMain (G : Gate D) : ∀ i, (main G i).V → Prop
  | .inl none, x => ∃ j, G.site j = x
  | .inl (some _), _ => True
  | .inr _, _ => True

theorem site_of {i : scheme.I} {v : ((net L).Piece i).V} (h : (net L).Boundary i v) :
    onMain G i v := by
  have f : ∀ s, onMain G (.inl (Site.place s)) (portAt G s) := by
    rintro (i|i)
    · exact trivial
    · exact ⟨i,rfl⟩
  cases h with
  | here e b =>
    cases b
    · exact f _
    · exact trivial

theorem assembly : (net L).Assembly G.p G.o := by
  refine ⟨levels L,G.op,?_,?_,?_,?_⟩
  · intro i s hs v hv w hw
    have pv := site_of L hv
    have pw := site_of L hw
    rcases i with ((_ | i)|e)
    · obtain ⟨j,rfl⟩ := pv
      obtain ⟨k,rfl⟩ := pw
      exact G.uniform hs k j
    · cases v; cases w; rfl
    · cases v; cases w; rfl
  · intro i v hv x xp
    have k := xp.trans ((levels L).boundary hv).ge
    obtain ⟨s,h,_⟩ := (trees L (.inl i)).spread v (Cpo.bot _) k
    exact ⟨s,h.sat,h.at_root⟩
  · rintro ⟨w,b⟩ z hz (_|_)
    · rfl
    cases b
    · exact (L.uniform _ hz).symm
    · exact L.uniform _ hz
  · rintro ⟨w,b⟩ x h k
    cases b
    · obtain ⟨z,hz,l,r,_⟩ := L.fill _ _ (h false) (h true) k
      exact ⟨z,hz,by rintro (_|_); exact l; exact r⟩
    · obtain ⟨z,hz,l,r,_⟩ := L.fill _ _ (h true) (h false) k.symm
      exact ⟨z,hz,by rintro (_|_); exact r; exact l⟩

def atlas : Atlas (net L).whole :=
  (assembly L).charts (fun k => (trees L k).atlas.some)

theorem realize (g : Good D) :
    ∃ h : (atlas L).T ⇒ₛ D, Presented (net L).whole h (atlas L).read := by
  apply (atlas L).representation g
  rintro ⟨k,i⟩
  exact (trees L k).label i

end Circuit
end StableBifiniteness

end

/-! ## StableBifiniteness.Signals -/
noncomputable section
/-! Coordinates on the section space of the six-link circuit. -/
universe u
namespace StableBifiniteness.Circuit
variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D} (L : Connector G)

/-- Relay value followed by the sections on the first and second connector. -/
abbrev Signal := D × (L.X.V → D) × (L.X.V → D)
abbrev State := (Port → D) × (G.X.V → D) × (Wire → Signal L)

def value (G : Gate D) (x : Port → D) (s : G.X.V → D) : Site → D
  | .outer i => x i
  | .inner i => G.pick s i

structure Joins (x y : D) (t : Signal L) : Prop where
  mid : t.1 ≤ G.p
  fst : L.X.sat t.2.1
  snd : L.X.sat t.2.2
  start : x = t.2.1 L.l
  front : t.1 = t.2.1 L.r
  back : t.1 = t.2.2 L.l
  finish : y = t.2.2 L.r

structure Legal (z : State L) : Prop where
  terminals : ∀ i, z.1 i ≤ G.p
  core : G.X.sat z.2.1
  links : ∀ w : Wire, Joins L (value G z.1 z.2.1 w.src)
    (value G z.1 z.2.1 w.dst) (z.2.2 w)

abbrev V := (net L).whole.V

def extern (z : V L → D) (i : Port) : D := z ⟨.inl (.inl (some i)),()⟩
def centre (z : V L → D) (v : G.X.V) : D := z ⟨.inl (.inl none),v⟩
def relay (z : V L → D) (w : Wire) : D := z ⟨.inl (.inr w),()⟩
def half (z : V L → D) (w : Wire) (b : Bool) (v : L.X.V) : D := z ⟨.inr (w,b),v⟩
def view (z : V L → D) : State L :=
  (extern L z,centre L z,fun w => (relay L z w,half L z w false,half L z w true))

def pack (s : State L) : V L → D
  | ⟨.inl (.inl (some i)),_⟩ => s.1 i
  | ⟨.inl (.inl none),v⟩ => s.2.1 v
  | ⟨.inl (.inr w),_⟩ => (s.2.2 w).1
  | ⟨.inr (w,false),v⟩ => (s.2.2 w).2.1 v
  | ⟨.inr (w,true),v⟩ => (s.2.2 w).2.2 v

theorem unpack (s : State L) : view L (pack L s) = s := rfl

theorem view_le (z t : V L → D) : z ≤ t ↔ view L z ≤ view L t := by
  constructor
  · intro l
    exact ⟨fun i => l _,fun v => l _,fun w => ⟨l _,fun v => l _,fun v => l _⟩⟩
  intro h
  rintro ⟨k,v⟩
  rcases k with ((_ | i)|w)|⟨w,_|_⟩
  · exact h.2.1 v
  · cases v; exact h.1 i
  · cases v; exact (h.2.2 w).1
  · exact (h.2.2 w).2.1 v
  · exact (h.2.2 w).2.2 v

theorem read_site (z : V L → D) (s : Site) :
    z ⟨.inl (.inl s.place),portAt G s⟩ = value G (extern L z) (centre L z) s := by
  cases s <;> rfl

theorem legal_view (z : V L → D) : (net L).whole.sat z ↔ Legal L (view L z) := by
  constructor
  · rintro ⟨t,m⟩
    refine ⟨fun i => t (.inl (.inl (some i))),t (.inl (.inl none)),fun w =>
      ⟨t (.inl (.inr w)),t (.inr (w,false)),t (.inr (w,true)),?_,?_,?_,?_⟩⟩
    · exact (read_site L z w.src).symm.trans (m (w,false) false)
    · exact m (w,false) true
    · exact m (w,true) true
    · exact (read_site L z w.dst).symm.trans (m (w,true) false)
  intro h
  constructor
  · rintro (((_|i)|w)|⟨w,_|_⟩)
    · exact h.core
    · exact h.terminals i
    · exact (h.links w).mid
    · exact (h.links w).fst
    · exact (h.links w).snd
  rintro ⟨w,_|_⟩ (_|_)
  · exact (read_site L z w.src).trans (h.links w).start
  · exact (h.links w).front
  · exact (read_site L z w.dst).trans (h.links w).finish
  · exact (h.links w).back

end StableBifiniteness.Circuit

end

/-! ## StableBifiniteness.Background -/
noncomputable section
/-! Active links transmit a high signal. On inactive links the two end
values can be prescribed independently, and the relay stays low. -/
universe u
namespace StableBifiniteness.Circuit
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D} (L : Connector G)

def active : Signal L := (G.u,L.a,L.a)
def peak : Signal L := (G.p,L.X.w,L.X.w)
def Idle (t : Signal L) := t.1 = G.u ∧ Trim L.toTrack t.2.1 ∧ Trim L.toTrack t.2.2

theorem lit : Joins L G.u G.u (active L) :=
  ⟨G.jump.lt.le,L.active,L.active,L.al.symm,L.ar.symm,L.al.symm,L.ar.symm⟩

theorem high : Joins L G.p G.p (peak L) :=
  ⟨le_rfl,L.tree.top,L.tree.top,L.wl.symm,L.wr.symm,L.wl.symm,L.wr.symm⟩

theorem high_ge : active L ≤ peak L :=
  ⟨G.jump.lt.le,L.tree.bound L.active,L.tree.bound L.active⟩

variable {L} {a b c d : D} {s t r : Signal L} {x y z : State L} {A B : Set Wire}

theorem Joins.drive (j : Joins L a b t) (on : active L ≤ t) (h : G.p ≤ a) : G.p ≤ b := by
  have l := L.drive _ j.fst on.2.1 (h.trans j.start.le)
  have m := (l.trans j.front.ge).trans j.back.le
  exact (L.drive _ j.snd on.2.2 m).trans j.finish.ge

theorem idle_exists (L : Connector G) (a₀ : G.u ≤ a) (a₁ : a ≤ G.p)
    (b₀ : G.u ≤ b) (b₁ : b ≤ G.p) : ∃ t, Joins L a b t ∧ Idle L t := by
  obtain ⟨f,hf,l,r,m⟩ := L.inactive a₀ a₁ le_rfl G.jump.lt.le
  obtain ⟨g,hg,l',r',m'⟩ := L.inactive le_rfl G.jump.lt.le b₀ b₁
  exact ⟨(G.u,f,g),⟨G.jump.lt.le,hf,hg,l.symm,r.symm,l'.symm,r'.symm⟩,rfl,m,m'⟩

theorem Idle.reflect (ht : Idle L t) (js : Joins L a b s) (jr : Joins L c d r)
    (st : s ≤ t) (mid : G.u ≤ r.1) (ac : a ≤ c) (bd : b ≤ d) : s ≤ r := by
  have ml := st.1.trans (ht.1.le.trans mid)
  exact ⟨ml,ht.2.1 _ js.fst st.2.1 _ jr.fst (js.start.ge.trans (ac.trans jr.start.le))
    (js.front.ge.trans (ml.trans jr.front.le)),ht.2.2 _ js.snd st.2.2 _ jr.snd
    (js.back.ge.trans (ml.trans jr.back.le)) (js.finish.ge.trans (bd.trans jr.finish.le))⟩

theorem Idle.le (hs : Idle L s) (js : Joins L a b s) (jr : Joins L c d r)
    (mid : G.u ≤ r.1) (ac : a ≤ c) (bd : b ≤ d) : s ≤ r :=
  hs.reflect js jr le_rfl mid ac bd

def dataLE (x y : State L) := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1

theorem dataLE.site (h : dataLE x y) (i : Site) :
    value G x.1 x.2.1 i ≤ value G y.1 y.2.1 i := by
  cases i with
  | outer a => exact h.1 a
  | inner a => exact h.2 (G.site a)

structure Ready (L : Connector G) (A : Set Wire) (x : State L) : Prop where
  legal : Legal L x
  low : ∀ i, G.u ≤ x.1 i
  base : G.g ≤ x.2.1
  relays : ∀ w, G.u ≤ (x.2.2 w).1
  on : ∀ w ∈ A, active L ≤ x.2.2 w

structure Background (L : Connector G) (A : Set Wire) (x : State L) : Prop where
  legal : Legal L x
  low : ∀ i, x.1 i = G.u
  base : x.2.1 = G.g
  on : ∀ w ∈ A, x.2.2 w = active L
  off : ∀ w ∉ A, Idle L (x.2.2 w)

theorem background (L : Connector G) (A : Set Wire) : ∃ x, Background L A x := by
  classical
  obtain ⟨t,ht,nt⟩ := idle_exists L (le_refl G.u) G.jump.lt.le le_rfl G.jump.lt.le
  let s := fun w => if w ∈ A then active L else t
  let x : State L := (fun _ => G.u,G.g,s)
  have v : ∀ i, value G x.1 x.2.1 i = G.u := by
    rintro (i|i)
    · rfl
    · exact G.low i
  refine ⟨x,⟨⟨fun _ => G.jump.lt.le,G.good,?_⟩,fun _ => rfl,rfl,
    fun _ h => ite_eq_left h,fun w h => ?_⟩⟩
  · intro w
    change Joins L (value G x.1 x.2.1 w.src) (value G x.1 x.2.1 w.dst) (s w)
    rw [v,v]
    unfold s
    split
    · exact lit L
    · exact ht
  · change Idle L (s w)
    rw [show s w = t from ite_eq_right h]
    exact nt

theorem Background.self (h : Background L A x) : Ready L A x := by
  refine ⟨h.legal,fun i => (h.low i).ge,h.base.ge,?_,fun _ a => (h.on _ a).ge⟩
  intro w
  by_cases m : w ∈ A
  · rw [h.on w m]
    exact le_rfl
  exact (h.off w m).1.ge

theorem Background.minimal (h : Background L A x) (g : Ready L A y) : x ≤ y := by
  have l : dataLE x y := ⟨fun i => (h.low i).le.trans (g.low i),h.base.le.trans g.base⟩
  refine ⟨l.1,l.2,?_⟩
  intro w
  by_cases m : w ∈ A
  · exact (h.on _ m).le.trans (g.on _ m)
  exact (h.off _ m).le (h.legal.links w) (g.legal.links w) (g.relays w) (l.site _) (l.site _)

theorem Background.forces (h : Background L A x) (hy : Legal L y) (xy : x ≤ y) :
    Ready L A y :=
  ⟨hy,fun i => (h.low i).ge.trans (xy.1 i),h.base.ge.trans xy.2.1,
    fun w => (h.self.relays w).trans (xy.2.2 w).1,
    fun w m => (h.on w m).ge.trans (xy.2.2 w)⟩

theorem Ready.weaken (r : Ready L B y) (s : A ⊆ B) : Ready L A y :=
  ⟨r.legal,r.low,r.base,r.relays,fun w m => r.on w (s m)⟩

theorem Ready.drive (r : Ready L A y) {w : Wire} (h : w ∈ A) :
    G.p ≤ value G y.1 y.2.1 w.src → G.p ≤ value G y.1 y.2.1 w.dst :=
  (r.legal.links w).drive (r.on w h)

end StableBifiniteness.Circuit

end

/-! ## StableBifiniteness.Terminals -/
noncomputable section
/-! Controlled sections and the three covers of the common background. -/
universe u
namespace StableBifiniteness.Circuit
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D} {L : Connector G}
    {x y z : State L} {A : Set Wire} {i : Port}

theorem binary_level {a : D} (l : G.u ≤ a) (h : a ≤ G.p) : a = G.u ∨ a = G.p := by
  by_cases e : G.p ≤ a
  · exact Or.inr (le_antisymm h e)
  exact Or.inl (le_antisymm (G.jump.greatest (Cpo.bot _) (lt_of_le_not_ge h e)) l)

theorem prescribe (L : Connector G) (A : Set Wire) (a : Port → D) (g : G.X.V → D)
    (lo : ∀ i, G.u ≤ a i) (hi : ∀ i, a i ≤ G.p) (gg : G.g ≤ g) (hg : G.X.sat g)
    (same : ∀ w ∈ A, value G a g w.src = value G a g w.dst) :
    ∃ z, Ready L A z ∧ z.1 = a ∧ z.2.1 = g ∧ ∀ w ∉ A, Idle L (z.2.2 w) := by
  have lower : ∀ s, G.u ≤ value G a g s := by
    rintro (i|i)
    · exact lo i
    · exact (G.low i).ge.trans (gg _)
  have upper : ∀ s, value G a g s ≤ G.p := by
    rintro (i|i)
    · exact hi i
    · exact G.limit hg _
  have get : ∀ w : Wire, ∃ t, Joins L (value G a g w.src) (value G a g w.dst) t ∧
      G.u ≤ t.1 ∧ (w ∈ A → active L ≤ t) ∧ (w ∉ A → Idle L t) := by
    intro w
    by_cases on : w ∈ A
    · rw [same _ on]
      rcases binary_level (lower w.dst) (upper w.dst) with eq|eq
      · rw [eq]
        exact ⟨_,lit L,le_rfl,fun _ => le_rfl,fun h => (h on).elim⟩
      rw [eq]
      exact ⟨_,high L,G.jump.lt.le,fun _ => high_ge L,fun h => (h on).elim⟩
    obtain ⟨t,ht,id⟩ := idle_exists L (lower w.src) (upper w.src) (lower w.dst) (upper w.dst)
    exact ⟨t,ht,id.1.ge,fun h => (on h).elim,fun _ => id⟩
  choose f hf using get
  exact ⟨(a,g,f),⟨⟨hi,hg,fun w => (hf w).1⟩,lo,gg,fun w => (hf w).2.1,
    fun w => (hf w).2.2.1⟩,rfl,rfl,fun w => (hf w).2.2.2⟩

def Raised (L : Connector G) (i : Port) (x : State L) : Prop := G.p ≤ x.1 i

def Clear (L : Connector G) (x : State L) : Prop := ∀ i, ¬ Raised L i x

theorem Background.clear (h : Background L A x) : Clear L x :=
  fun i e => G.jump.lt.not_ge (le_trans e (h.low i).le)

theorem Background.base_le (h : Background L ∅ x) (k : Background L A y) : x ≤ y :=
  h.minimal (k.self.weaken (Set.empty_subset _))

structure Single (L : Connector G) (i : Port) (y : State L) : Prop where
  ok : Ready L ∅ y
  up : Raised L i y
  other : ∀ j, j ≠ i → y.1 j = G.u
  core : y.2.1 = G.g
  off : ∀ w, Idle L (y.2.2 w)

theorem single_state (L : Connector G) (i : Port) : ∃ y, Single L i y := by
  let a := fun j => if j = i then G.p else G.u
  have lo : ∀ j, G.u ≤ a j := by
    intro j
    unfold a
    split
    · exact G.jump.lt.le
    · exact le_rfl
  have hi : ∀ j, a j ≤ G.p := by
    intro j
    unfold a
    split
    · exact le_rfl
    · exact G.jump.lt.le
  obtain ⟨z,r,v,w,id⟩ := prescribe L ∅ a G.g lo hi le_rfl G.good (fun _ h => h.elim)
  refine ⟨z,r,?_,?_,w,fun t => id t (fun h => h)⟩
  · exact (show a i = G.p from ite_eq_left rfl).ge.trans (congrFun v i).ge
  intro j n
  exact (congrFun v j).trans (ite_eq_right n)

theorem Single.le_iff (s : Single L i y) (r : Ready L ∅ z) :
    y ≤ z ↔ Raised L i z := by
  refine ⟨fun h => le_trans s.up (h.1 i),fun u => ?_⟩
  have l : y.1 ≤ z.1 := by
    intro j
    by_cases eq : j = i
    · subst j; exact (s.ok.legal.terminals i).trans u
    exact (s.other j eq).le.trans (r.low j)
  have d : dataLE y z := ⟨l,s.core.le.trans r.base⟩
  exact ⟨l,d.2,fun w => (s.off w).le (s.ok.legal.links _) (r.legal.links _)
    (r.relays w) (d.site _) (d.site _)⟩

theorem Single.cover (s : Single L i y) (b : Background L ∅ x)
    (hz : Legal L z) (zy : z ≤ y) (n : ¬ y ≤ z) (xz : x ≤ z) : z ≤ x := by
  have no : ¬ Raised L i z := fun h => n ((s.le_iff (b.forces hz xz)).mpr h)
  have term : z.1 ≤ x.1 := by
    intro j
    rw [b.low]
    by_cases eq : j = i
    · subst j
      exact G.jump.greatest (Cpo.bot _) (lt_of_le_not_ge (hz.terminals i) no)
    exact (zy.1 j).trans (s.other _ eq).le
  have d : dataLE z x := ⟨term,zy.2.1.trans (s.core.le.trans b.base.ge)⟩
  exact ⟨term,d.2,fun w => (s.off w).reflect (hz.links _) (b.legal.links _) (zy.2.2 w)
    (b.self.relays w) (d.site _) (d.site _)⟩

end StableBifiniteness.Circuit

end

/-! ## StableBifiniteness.Tests -/
noncomputable section
/-! Three atoms suffice. To obtain strictness activate A to B in addition
to the arms, unless the reverse of a single-input implication already holds. -/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] [Cpo D]

theorem Atlas.cap {X : Diagram D} (a : Atlas X) {z v : X.V → D} (hz : X.sat z)
    (hv : X.sat v) : X.sat (fun i => z i ⊓ₛ v i) := by
  have l := a.bound hz
  have r := a.bound hv
  refine a.solve (fun i => (Cpo.m.l (l i) (r i)).trans (l i)) ?_
  intro i j d e x xd
  rw [Cpo.m.le_cap (l i) (r i),Cpo.m.le_cap (l j) (r j)]
  exact and_congr (a.valid hz e x xd) (a.valid hv e x xd)

namespace Circuit

variable {G : Gate D} {L : Connector G} {x y z : State L} {A : Set Wire} {i j : Port}

def Implies (L : Connector G) (A : Set Wire) (i j : Port) :=
  ∀ z, Ready L A z → Raised L i z → Raised L j z

theorem ring (L : Connector G) (i : Port) : Implies L {.ring i} i (cycle i) :=
  fun _ h => h.drive (w := .ring i) (Set.mem_singleton _)

def arms : Set Wire := {.arm .A,.arm .B,.arm .C}

theorem joint (h : Ready L arms z) (a : Raised L .A z) (b : Raised L .B z) :
    Raised L .C z := by
  have p := h.drive (w := .arm .A) (by simp [arms]) a
  have q := h.drive (w := .arm .B) (by simp [arms]) b
  exact h.drive (w := .arm .C) (by simp [arms]) (G.both.1 _ h.legal.core h.base p q)

def switch (G : Gate D) (i : Port) (j : Port) := if j = i then G.p else G.u

theorem arm_witness (L : Connector G) {i : Port} (n : i ≠ .C) {g : G.X.V → D}
    (hg : G.X.sat g) (gg : G.g ≤ g) (same : ∀ j, G.pick g j = switch G i j) :
    ¬ Implies L arms i .C := by
  have lo : ∀ j, G.u ≤ switch G i j := fun j => (G.low j).ge.trans
    ((gg (G.site j)).trans (same j).le)
  have hi : ∀ j, switch G i j ≤ G.p := fun j => (same j).ge.trans (G.limit hg j)
  have agree : ∀ w ∈ arms, value G (switch G i) g w.src = value G (switch G i) g w.dst := by
    rintro w (rfl|rfl|eq)
    · exact (same .A).symm
    · exact (same .B).symm
    change w = .arm .C at eq
    subst w
    exact same .C
  obtain ⟨z,r,eq,_,_⟩ := prescribe L arms _ g lo hi gg hg agree
  intro imp
  have a : Raised L i z := (show switch G i i = G.p from ite_eq_left rfl).ge.trans (congrFun eq i).ge
  have c := imp z r a
  exact G.jump.lt.not_ge (le_trans c ((congrFun eq .C).le.trans
    (show switch G i .C = G.u from ite_eq_right (Ne.symm n)).le))

theorem not_left (L : Connector G) : ¬ Implies L arms .A .C := by
  obtain ⟨g,hg,gg,a,b,c⟩ := G.witness_A
  apply arm_witness L (by decide) hg gg
  rintro (_|_|_)
  · exact a
  · exact b
  · exact c

theorem not_right (L : Connector G) : ¬ Implies L arms .B .C := by
  obtain ⟨g,hg,gg,a,b,c⟩ := G.witness_B
  apply arm_witness L (by decide) hg gg
  rintro (_|_|_)
  · exact a
  · exact b
  · exact c

theorem Implies.failure (n : ¬ Implies L A i j) :
    ∃ z, Ready L A z ∧ Raised L i z ∧ ¬ Raised L j z := by
  by_contra h
  exact n fun z r q => Classical.byContradiction fun nj => h ⟨z,r,q,nj⟩

theorem intersect (hx : Ready L A x) (hy : Ready L A y) (u : Raised L i x) (v : Raised L i y) :
    ∃ z, Ready L A z ∧ Raised L i z ∧ z ≤ x ∧ z ≤ y := by
  have h := (legal_view L (pack L x)).mpr hx.legal
  have k := (legal_view L (pack L y)).mpr hy.legal
  let m := fun t => pack L x t ⊓ₛ pack L y t
  have l := (atlas L).bound h
  have r := (atlas L).bound k
  have hz : Legal L (view L m) := (legal_view L m).mp ((atlas L).cap h k)
  have zx : view L m ≤ x := (view_le L _ (pack L x)).mp fun t => Cpo.m.l (l t) (r t)
  have zy : view L m ≤ y := (view_le L _ (pack L y)).mp fun t => Cpo.m.r (l t) (r t)
  obtain ⟨b,hb⟩ := background L A
  have bx := (view_le L (pack L b) (pack L x)).mpr (hb.minimal hx)
  have by' := (view_le L (pack L b) (pack L y)).mpr (hb.minimal hy)
  have bz : b ≤ view L m := (view_le L (pack L b) m).mp fun t =>
    Cpo.m.lb (l t) (r t) (bx t) (by' t)
  exact ⟨_,hb.forces hz bz,Cpo.m.lb (hx.legal.terminals i) (hy.legal.terminals i) u v,zx,zy⟩

def augmented : Set Wire := insert (.ring .A) arms

theorem activate (h : Ready L arms z) (a : ¬ Raised L .A z) (b : ¬ Raised L .B z) :
    ∃ t, Ready L augmented t ∧ t.1 = z.1 := by
  let f := fun w => if w = Wire.ring .A then active L else z.2.2 w
  let t : State L := (z.1,z.2.1,f)
  have lo : z.1 .A = G.u := le_antisymm
    (G.jump.greatest (Cpo.bot _) (lt_of_le_not_ge (h.legal.terminals _) a)) (h.low _)
  have hi : z.1 .B = G.u := le_antisymm
    (G.jump.greatest (Cpo.bot _) (lt_of_le_not_ge (h.legal.terminals _) b)) (h.low _)
  have link : ∀ w : Wire, Joins L (value G z.1 z.2.1 w.src)
      (value G z.1 z.2.1 w.dst) (f w) := by
    intro w
    by_cases eq : w = .ring .A
    · subst w
      change Joins L (z.1 .A) (z.1 .B) (active L)
      rw [lo,hi]
      exact lit L
    rw [show f w = z.2.2 w from ite_eq_right eq]
    exact h.legal.links _
  refine ⟨t,⟨⟨h.legal.terminals,h.legal.core,link⟩,h.low,h.base,?_,?_⟩,rfl⟩
  · intro w
    change G.u ≤ (f w).1
    unfold f
    split
    · exact le_rfl
    · exact h.relays _
  intro w m
  change active L ≤ f w
  by_cases eq : w = .ring .A
  · exact (show f w = active L from ite_eq_left eq).ge
  exact (h.on w ((show w = .ring .A ∨ w ∈ arms from m).resolve_left eq)).trans
    (show f w = z.2.2 w from ite_eq_right eq).ge

theorem strict (L : Connector G) :
    ∃ i j A, Implies L A i j ∧ ¬ Implies L A j i := by
  by_cases p : Implies L arms .C .A
  · exact ⟨_,_,_,p,not_left L⟩
  by_cases q : Implies L arms .C .B
  · exact ⟨_,_,_,q,not_right L⟩
  obtain ⟨x,hx,u,a⟩ := Implies.failure p
  obtain ⟨y,hy,v,b⟩ := Implies.failure q
  obtain ⟨z,hz,c,zx,zy⟩ := intersect hx hy u v
  have n : ¬ Raised L .A z := fun h => a (le_trans h (zx.1 .A))
  obtain ⟨t,ht,e⟩ := activate hz n (fun h => b (le_trans h (zy.1 .B)))
  refine ⟨.A,.C,augmented,?_,?_⟩
  · intro w hw highA
    exact joint (hw.weaken (Set.subset_insert ..)) highA
      (hw.drive (w := .ring .A) (Set.mem_insert ..) highA)
  intro rev
  have r := rev t ht (le_trans c (congrFun e .C).ge)
  exact n (le_trans r (congrFun e .A).le)

end Circuit
end StableBifiniteness

end

/-! ## StableBifiniteness.Exhibit -/
noncomputable section
/-! Passing to the upper cone of the common background. -/
universe u v
namespace StableBifiniteness.Circuit
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {G : Gate D} {L : Connector G}
    {Y : Type v} [PartialOrder Y] [Cpo Y] {h : Y}

structure Exhibit (L : Connector G) (h : Y) (read : Y → State L) : Prop where
  small : (Iic h).Finite
  compact : ∀ v ≤ h, Compact v
  bottom : Background L ∅ (read Cpo.zero)
  sound : ∀ v ≤ h, Ready L ∅ (read v)
  onto : ∀ z, Ready L ∅ z → ∃ v ≤ h, read v = z
  order : ∀ {v w}, v ≤ h → w ≤ h → (v ≤ w ↔ read v ≤ read w)

theorem exhibit (L : Connector G) {r : Y → V L → D} (t : Presented (net L).whole h r) :
    ∃ b : Y, Compact b ∧ ∃ j : Cone b, ∃ read, Exhibit L j read := by
  obtain ⟨x,bx⟩ := background L ∅
  have px : (net L).whole.sat (pack L x) := (legal_view L _).mpr bx.legal
  obtain ⟨b,bh,rb⟩ := t.onto _ px
  let j : Cone b := ⟨h,bh⟩
  let read : Cone b → State L := fun v => view L (r v.val)
  have s : read Cpo.zero = x := (congrArg (view L) rb).trans (unpack L x)
  have hb : Background L ∅ (read Cpo.zero) := s.symm ▸ bx
  have order : ∀ {v w : Cone b}, v ≤ j → w ≤ j → (v ≤ w ↔ read v ≤ read w) :=
    fun {v w} hv hw => (t.faithful (v := v.val) (w := w.val) hv hw).trans (view_le L _ _)
  refine ⟨b,t.compact _ bh,j,read,Cone.small t.small,
    fun _ he => Cone.compact (t.compact _ he),hb,?_,?_,fun l r => order l r⟩
  · intro v vh
    exact hb.forces ((legal_view L _).mp (t.sound _ vh))
      ((order (Cpo.bot _) vh).mp (Cpo.bot _))
  intro z rz
  obtain ⟨v,vh,rv⟩ := t.onto (pack L z) ((legal_view L _).mpr rz.legal)
  have bv : b ≤ v := (t.faithful bh vh).mpr (by
    rw [rb,rv]
    exact (view_le L _ _).mpr (bx.minimal rz))
  exact ⟨⟨v,bv⟩,vh,(congrArg (view L) rv).trans (unpack L z)⟩

namespace Exhibit
variable {read : Y → State L} (E : Exhibit L h read) {U : Port → Y}
    {A : Set Wire} {i j : Port} {K : Y}

include E

theorem atoms : ∃ U : Port → Y, ∀ i, U i ≤ h ∧ Single L i (read (U i)) := by
  have f : ∀ i, ∃ u ≤ h, Single L i (read u) := by
    intro i
    obtain ⟨x,hx⟩ := single_state L i
    obtain ⟨v,vh,r⟩ := E.onto x hx.ok
    exact ⟨v,vh,r.symm ▸ hx⟩
  choose U l w using f
  exact ⟨U,fun i => ⟨l i,w i⟩⟩

variable (t : ∀ i, U i ≤ h ∧ Single L i (read (U i)))
include t

theorem detect {z : Y} (zh : z ≤ h) (i : Port) :
    U i ≤ z ↔ Raised L i (read z) :=
  (E.order (t i).1 zh).trans ((t i).2.le_iff (E.sound z zh))

theorem atom (i : Port) : Atom (U i) := by
  have l := (t i).1
  have u := (t i).2
  refine ⟨le_rfl,lt_of_le_not_ge (Cpo.bot _) (fun e =>
    E.bottom.clear i ((E.detect t (Cpo.bot _) i).mp e)),?_⟩
  intro z _ zu
  have zh := zu.le.trans l
  exact (E.order zh (Cpo.bot _)).mpr (u.cover E.bottom (E.sound z zh).legal
    ((E.order zh l).mp zu.le) (fun e => zu.not_ge ((E.order l zh).mpr e))
    ((E.order (Cpo.bot _) zh).mp (Cpo.bot _)))

theorem base (A : Set Wire) : ∃ K ≤ h, Background L A (read K) ∧ Misses U K := by
  obtain ⟨x,hx⟩ := background L A
  obtain ⟨K,kh,r⟩ := E.onto _ (hx.self.weaken (Set.empty_subset _))
  have b : Background L A (read K) := r.symm ▸ hx
  exact ⟨K,kh,b,fun i e => b.clear i ((E.detect t kh i).mp e)⟩

theorem fire (kh : K ≤ h) (bk : Background L A (read K)) :
    Fires h K (U i) (U j) ↔ Implies L A i j := by
  constructor
  · intro f x hx hi
    obtain ⟨w,wh,r⟩ := E.onto _ (hx.weaken (Set.empty_subset _))
    have h' : Ready L A (read w) := r.symm ▸ hx
    have i' : Raised L i (read w) := r.symm ▸ hi
    have kw := (E.order kh wh).mpr (bk.minimal h')
    exact r ▸ (E.detect t wh j).mp (f w wh kw ((E.detect t wh i).mpr i'))
  intro f w wh kw e
  exact (E.detect t wh j).mpr
    (f _ (bk.forces (E.sound w wh).legal ((E.order kh wh).mp kw))
      ((E.detect t wh i).mp e))

omit t in
theorem test : ∃ U, Test h U := by
  obtain ⟨U,T⟩ := E.atoms
  refine ⟨U,E.small,E.compact,fun i => (T i).1,E.atom T,?_,?_,?_⟩
  · intro i
    obtain ⟨k,kh,hk,m⟩ := E.base T {.ring i}
    exact ⟨_,kh,m,(E.fire T kh hk).mpr (ring L i)⟩
  · obtain ⟨k,kh,hk,m⟩ := E.base T arms
    refine ⟨_,kh,m,?_,fun f => not_left L ((E.fire T kh hk).mp f),
      fun f => not_right L ((E.fire T kh hk).mp f)⟩
    intro w wh kw a b
    have r := hk.forces (E.sound w wh).legal ((E.order kh wh).mp kw)
    exact (E.detect T wh .C).mpr (joint r ((E.detect T wh .A).mp a) ((E.detect T wh .B).mp b))
  obtain ⟨i,j,A,f,r⟩ := strict L
  obtain ⟨k,kh,hk,m⟩ := E.base T A
  exact ⟨i,j,k,kh,m,(E.fire T kh hk).mpr f,fun g => r ((E.fire T kh hk).mp g)⟩

end Exhibit

theorem intrinsic_test (L : Connector G) (g : Good D) :
    ∃ b : (atlas L).T ⇒ₛ D, Compact b ∧ ∃ j : Cone b, ∃ U, Test j U := by
  obtain ⟨_,t⟩ := realize L g
  obtain ⟨b,k,j,_,e⟩ := exhibit L t
  exact ⟨b,k,j,e.test⟩

end StableBifiniteness.Circuit

end

/-! ## StableBifiniteness.Actions -/
noncomputable section
/-! The three independent operations on fixed steps of Section 6. -/
universe u v
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
    {h K a b v : Y} {x y z w : X} {U : Port → Y} {P : End (X ⇒ₛ Y)}

def Fixes (P : End (X ⇒ₛ Y)) (x : X) (a : Y) : Prop :=
  ∃ k : Compact x, P (step k a) = step k a

theorem Fixes.at' (f : Fixes P x a) (k : Compact x) : P (step k a) = step k a :=
  f.choose_spec

def FixedK (P : End (X ⇒ₛ Y)) (h : Y) : Prop :=
  ∀ k, k ≤ h → P (Hom.const X k) = Hom.const X k

theorem fixed_const_le (hk : FixedK P h) {f : X ⇒ₛ Y} (kh : K ≤ h)
    (l : ∀ t, K ≤ f t) (x : X) : K ≤ P f x :=
  (show K ≤ P (Hom.const X K) x from (congrArg (fun g : X ⇒ₛ Y => g x)
    (hk K kh)).ge).trans ((P.mono (Hom.const_le l)).1 x)

theorem Fixes.lower (fix : Fixes P x a) {f : X ⇒ₛ Y}
    (k : Compact x) (le : step k a ≤ f) (xy : x ≤ y) : a ≤ P f y :=
  (step_high k a xy).ge.trans ((congrArg (fun g : X ⇒ₛ Y => g y)
    (fix.at' k)).ge.trans ((P.mono le).1 y))

theorem fix_by_value (hp : P ≤ Hom.ident (X ⇒ₛ Y)) {f : X ⇒ₛ Y}
    (k : Compact x) (le : step k a ≤ f) (l : a ≤ P f x) : Fixes P x a := by
  have sub : step k a ≤ P f := by
    apply Hom.below le (hp.1 f)
    intro t
    by_cases xt : x ≤ t
    · rw [step_high k a xt]
      exact l.trans ((P f).mono xt)
    rw [step_low k a xt]
    exact Cpo.bot _
  exact ⟨k,le_antisymm (hp.1 _) (hp.2 le sub le_rfl)⟩

theorem copy_at (hp : P ≤ Hom.ident (X ⇒ₛ Y)) (hk : FixedK P h)
    (test : Test h U) {i : Port} (fx : Fixes P x (U i)) :
    Fixes P x (U (cycle i)) := by
  obtain ⟨K,kh,miss,fire⟩ := test.ring i
  obtain ⟨J,m,jh⟩ := local_join test.small kh (test.below i)
  have fj := fire J jh m.left m.right
  let k := fx.choose
  let f := threshold k m.left
  have atx : f x = J := high k m.left le_rfl
  have l : ∀ t, K ≤ f t := by
    intro t
    by_cases xt : x ≤ t
    · exact m.left.trans (high k m.left xt).ge
    exact (low k m.left xt).ge
  have dom : ∀ j, U j ≤ J → step k (U j) ≤ f := by
    intro j hj
    apply step_le k (hj.trans atx.ge)
    intro t _ n
    dsimp [f]
    rw [low k m.left n]
    exact (test.atom j).disjoint (test.below j) kh (miss j)
  have pf : J ≤ P f x :=
    m.least (fixed_const_le hk kh l x) (fx.lower k (dom i m.right) le_rfl)
      (((show P f ≤ f from hp.1 f).1 x).trans atx.le)
  exact fix_by_value hp k (dom _ fj) (fj.trans pf)

theorem all_at (hp : P ≤ Hom.ident (X ⇒ₛ Y)) (hk : FixedK P h)
    (test : Test h U) {i : Port} (fx : Fixes P x (U i)) (j : Port) : Fixes P x (U j) := by
  have f1 := copy_at hp hk test fx
  have f2 := copy_at hp hk test f1
  cases i <;> cases j <;> first | exact fx | exact f1 | exact f2

theorem down_at (hp : P ≤ Hom.ident (X ⇒ₛ Y)) (hk : FixedK P h)
    (test : Test h U) (fx : ∀ i, Fixes P x (U i))
    (kz : Compact z) (zx : z ≤ x) : ∀ i, Fixes P z (U i) := by
  obtain ⟨i,j,K,kh,miss,fire,rev⟩ := test.strict
  obtain ⟨J,m,jh⟩ := local_join test.small kh (test.below i)
  obtain ⟨M,n,mh⟩ := local_join test.small kh (test.below j)
  have jm := fire J jh m.left m.right
  have mj := Cpo.m.least_mub n mh jh m.left jm
  have im : ¬ U i ≤ M :=
    fun im => rev (fun w wh kw jw => im.trans (Cpo.m.least_mub n mh wh kw jw))
  let k := (fx i).choose
  let f := twoSteps k kz m.left mj
  have hi : ∀ t, x ≤ t → f t = J := by
    intro t xt
    dsimp [f]
    rw [twoSteps_app,
      bitOn k xt,bitOn kz (zx.trans xt)]
    rfl
  have mid : ∀ t, z ≤ t → ¬ x ≤ t → f t = M := by
    intro t zt xt
    dsimp [f]
    rw [twoSteps_app,bitOff k xt,bitOn kz zt]
    rfl
  have lo : ∀ t, ¬ z ≤ t → f t = K := by
    intro t zt
    dsimp [f]
    rw [twoSteps_app,bitOff k (fun e => zt (zx.trans e)),bitOff kz zt]
    exact Cpo.m.cap_left n.left
  have base : ∀ t, K ≤ f t := by
    intro t
    by_cases xt : x ≤ t
    · exact m.left.trans (hi t xt).ge
    by_cases zt : z ≤ t
    · exact n.left.trans (mid t zt xt).ge
    exact (lo t zt).ge
  have si : step k (U i) ≤ f := by
    apply step_le k (m.right.trans (hi x le_rfl).ge)
    intro t _ xt
    by_cases zt : z ≤ t
    · rw [mid t zt xt]
      exact (test.atom i).disjoint (test.below i) mh im
    rw [lo t zt]
    exact (test.atom i).disjoint (test.below i) kh (miss i)
  have pf : J ≤ P f x :=
    m.least (fixed_const_le hk kh base x) ((fx i).lower k si le_rfl)
      (((show P f ≤ f from hp.1 f).1 x).trans (hi x le_rfl).le)
  have sz : U j ≤ f z := by
    by_cases xz : x ≤ z
    · exact jm.trans (hi z xz).ge
    exact n.right.trans (mid z le_rfl xz).ge
  have sj : step kz (U j) ≤ f := by
    apply step_le kz sz
    intro t _ zt
    rw [lo t zt]
    exact (test.atom j).disjoint (test.below j) kh (miss j)
  have pj : U j ≤ P f z :=
    (show P f ≤ f from hp.1 f).2 zx (jm.trans pf) sz
  exact all_at hp hk test (i := j) (fix_by_value hp kz sj pj)

theorem join_at (hp : P ≤ Hom.ident (X ⇒ₛ Y)) (hk : FixedK P h)
    (test : Test h U) (fx : ∀ i, Fixes P x (U i)) (fy : ∀ i, Fixes P y (U i))
    (kw : Compact w) (mw : Mub x y w) : ∀ i, Fixes P w (U i) := by
  obtain ⟨K,kh,_,both,noA,noB⟩ := test.both
  obtain ⟨L,ml,lh⟩ := local_join test.small kh (test.below .A)
  obtain ⟨R,mr,rh⟩ := local_join test.small kh (test.below .B)
  obtain ⟨J,mj,jh⟩ := local_join test.small lh rh
  have lj := mj.left
  have rj := mj.right
  have aj := ml.right.trans lj
  have bj := mr.right.trans rj
  have cj := both J jh (ml.left.trans lj) aj bj
  have cl : ¬ U .C ≤ L :=
    fun e => noA (fun t th kt at' => e.trans (Cpo.m.least_mub ml lh th kt at'))
  have cr : ¬ U .C ≤ R :=
    fun e => noB (fun t th kt bt => e.trans (Cpo.m.least_mub mr rh th kt bt))
  have ar : ¬ U .A ≤ R := fun e => cr (both R rh mr.left e mr.right)
  have bl : ¬ U .B ≤ L := fun e => cl (both L lh ml.left ml.right e)
  let N := L ⊓ₛ R
  have nl : N ≤ L := Cpo.m.l lh rh
  have nr : N ≤ R := Cpo.m.r lh rh
  have kn : K ≤ N := Cpo.m.lb lh rh ml.left mr.left
  let kx := (fx .A).choose
  let ky := (fy .B).choose
  let f := twoSteps kx ky lj rj
  have lo : ∀ t, ¬ x ≤ t → ¬ y ≤ t → f t = N := by
    intro t xt yt
    dsimp [f]
    rw [twoSteps_app,bitOff kx xt,bitOff ky yt]
    rfl
  have left : ∀ t, x ≤ t → ¬ y ≤ t → f t = L := by
    intro t xt yt
    dsimp [f]
    rw [twoSteps_app,bitOn kx xt,bitOff ky yt]
    rfl
  have right : ∀ t, ¬ x ≤ t → y ≤ t → f t = R := by
    intro t xt yt
    dsimp [f]
    rw [twoSteps_app,bitOff kx xt,bitOn ky yt]
    rfl
  have hi : ∀ t, x ≤ t → y ≤ t → f t = J := by
    intro t xt yt
    dsimp [f]
    rw [twoSteps_app,bitOn kx xt,bitOn ky yt]
    rfl
  have ht : ∀ t, f t ≤ h := by
    intro t
    by_cases xt : x ≤ t <;> by_cases yt : y ≤ t
    · exact (hi t xt yt).le.trans jh
    · exact (left t xt yt).le.trans lh
    · exact (right t xt yt).le.trans rh
    · exact (lo t xt yt).le.trans (nl.trans lh)
  have nf : ∀ t, N ≤ f t := by
    intro t
    by_cases xt : x ≤ t <;> by_cases yt : y ≤ t
    · exact (nl.trans lj).trans (hi t xt yt).ge
    · exact nl.trans (left t xt yt).ge
    · exact nr.trans (right t xt yt).ge
    · exact (lo t xt yt).ge
  have sa : step kx (U .A) ≤ f := by
    apply step_le kx
    · by_cases yx : y ≤ x
      · exact aj.trans (hi x le_rfl yx).ge
      exact ml.right.trans (left x le_rfl yx).ge
    intro t _ xt
    apply (test.atom .A).disjoint (test.below _) (ht t)
    intro e
    by_cases yt : y ≤ t
    · exact ar (e.trans (right t xt yt).le)
    exact ar ((e.trans (lo t xt yt).le).trans nr)
  have sb : step ky (U .B) ≤ f := by
    apply step_le ky
    · by_cases xy : x ≤ y
      · exact bj.trans (hi y xy le_rfl).ge
      exact mr.right.trans (right y xy le_rfl).ge
    intro t _ yt
    apply (test.atom .B).disjoint (test.below _) (ht t)
    intro e
    by_cases xt : x ≤ t
    · exact bl (e.trans (left t xt yt).le)
    exact bl ((e.trans (lo t xt yt).le).trans nl)
  have sc : step kw (U .C) ≤ f := by
    apply step_le kw (cj.trans (hi w mw.left mw.right).ge)
    rintro t ⟨v,tv,wv⟩ wt
    apply (test.atom .C).disjoint (test.below _) (ht t)
    intro e
    by_cases xt : x ≤ t <;> by_cases yt : y ≤ t
    · exact wt (Cpo.m.least_mub mw wv tv xt yt)
    · exact cl (e.trans (left t xt yt).le)
    · exact cr (e.trans (right t xt yt).le)
    · exact cl ((e.trans (lo t xt yt).le).trans nl)
  have fw := ((show P f ≤ f from hp.1 f).1 w).trans (ht w)
  have kc := kn.trans (fixed_const_le hk (nl.trans lh) nf w)
  have cc := both (P f w) fw kc ((fx .A).lower kx sa mw.left) ((fy .B).lower ky sb mw.right)
  exact all_at hp hk test (i := .C) (fix_by_value hp kw sc cc)

/-- The finite seeds force every step in the closure, without a
finitariness assumption on any higher type. -/
theorem force_steps (test : Test h U) {B : Set X} (cl : Closed Cpo.zero B)
    (sub : ∀ x ∈ B, Compact x) (gen : Generated Cpo.zero B) :
    ∃ S : Set (X ⇒ₛ Y), S.Finite ∧ (∀ a ∈ S, Compact a) ∧
      ∀ P : End (X ⇒ₛ Y), P ≤ Hom.ident _ → (∀ a ∈ S, P a = a) →
        ∀ x ∈ B, ∀ i, Fixes P x (U i) := by
  obtain ⟨S,fs,sb,gs⟩ := gen
  let T := insert Cpo.zero S
  have tb : T ⊆ B := Set.insert_subset cl.base sb
  have tf : T.Finite := fs.insert _
  let := tf.to_subtype
  let seeds : Set (X ⇒ₛ Y) := (Hom.const X '' Iic h) ∪
    ⋃ i : Port, Set.range (fun x : T => step (sub x (tb x.property)) (U i))
  have fin : seeds.Finite := (test.small.image _).union
    (Set.finite_iUnion (fun _ => Set.finite_range _))
  have small : ∀ s ∈ seeds, Compact s := by
    rintro s (⟨v,vh,rfl⟩|l)
    · exact compact_const _ (test.compact v vh)
    obtain ⟨i,a,eq⟩ := Set.mem_iUnion.mp l
    rw [← eq]
    exact step_compact _ (test.compact _ (test.below i))
  refine ⟨seeds,fin,small,?_⟩
  intro P hp fixed
  have hk : FixedK P h := fun k kh => fixed _ (Or.inl ⟨k,kh,rfl⟩)
  let W := {x | x ∈ B ∧ ∀ i, Fixes P x (U i)}
  have tw : T ⊆ W := by
    intro x hx
    refine ⟨tb hx,fun i => ⟨sub x (tb hx),fixed _ (Or.inr ?_)⟩⟩
    exact Set.mem_iUnion.mpr ⟨i,⟨⟨x,hx⟩,rfl⟩⟩
  have cw : Closed Cpo.zero W := by
    refine ⟨tw (Set.mem_insert _ _),fun _ _ => Cpo.bot _,?_,?_⟩
    · intro x y hy cx xy
      have xb := cl.down hy.1 cx xy
      exact ⟨xb,down_at hp hk test hy.2 (sub x xb) xy⟩
    intro x y w hx hy mu
    have wb := cl.join hx.1 hy.1 mu
    exact ⟨wb,join_at hp hk test hx.2 hy.2 (sub w wb) mu⟩
  have bw := gs W cw (fun _ hs => tw (Set.mem_insert_of_mem _ hs))
  exact fun _ hx => (bw hx).2

end StableBifiniteness

end

/-! ## StableBifiniteness.Chains -/
noncomputable section
/-! Countability excludes all infinite chains of compacts below one compact.
This proves both chain conditions of Lemma 2.2 at the same time. -/
universe u
namespace StableBifiniteness
open Set

def Omega (X : Type u) [PartialOrder X] : Prop :=
  Algebraic X ∧ {x : X | Compact x}.Countable

variable {X : Type u} [PartialOrder X] {S A : Set X} {d a : X}

omit [PartialOrder X] in
theorem no_all_codes (hc : S.Countable) (decode : X → Set ℕ)
    (hall : ∀ T, ∃ x ∈ S, decode x = T) : False := by
  have ne : S.Nonempty := by
    obtain ⟨x,hx,_⟩ := hall ∅
    exact ⟨x,hx⟩
  obtain ⟨f,hf⟩ := hc.exists_eq_range ne
  apply Function.cantor_surjective (fun n => decode (f n))
  intro T
  obtain ⟨x,hx,e⟩ := hall T
  obtain ⟨n,rfl⟩ := (show x ∈ Set.range f from hf ▸ hx)
  exact ⟨n,e⟩

theorem min_from_sequences (none : ∀ f : ℕ → X, (∀ n, f n ∈ S) → StrictAnti f → False)
    (ne : S.Nonempty) : ∃ x, Minimal (· ∈ S) x := by
  classical
  by_contra hn
  have down : ∀ x : S, ∃ y : S, y.val < x.val := by
    intro x
    by_contra n
    apply hn
    refine ⟨x,x.property,?_⟩
    intro y hy yx
    by_contra xy
    exact n ⟨⟨y,hy⟩,lt_of_le_not_ge yx xy⟩
  choose g hg using down
  let t : S := ⟨ne.choose,ne.choose_spec⟩
  let f : ℕ → S := fun n => g^[n] t
  apply none (fun n => (f n).val) (fun n => (f n).property)
  apply strictAnti_nat_of_succ_lt
  intro n
  change (g^[Nat.succ n] t).val < (g^[n] t).val
  rw [Function.iterate_succ_apply']
  exact hg _

theorem max_from_sequences (none : ∀ f : ℕ → X, (∀ n, f n ∈ S) → StrictMono f → False)
    (ne : S.Nonempty) : ∃ x, Maximal (· ∈ S) x :=
  min_from_sequences (X := OrderDual X) (S := S) (fun f hf hm =>
    none f hf (fun _ _ h => hm h)) ne

def ChainBelow (d : X) (S : Set X) : Prop :=
  (∀ x ∈ S, Compact x ∧ x ≤ d) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x)

variable [Cpo X]

theorem chain_map (small : ∀ x ∈ A, Compact x) (bot : Cpo.zero ∈ A)
    (lin : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x) :
    ∃ f : End X, ∀ x, Compact x → (f x = x ↔ x ∈ A) := by
  let S := fun x => A ∩ Iic x
  have dir : ∀ x, Asc (S x) := by
    intro x
    refine ⟨⟨_,bot,Cpo.bot _⟩,?_⟩
    intro u v hu hv
    rcases lin u hu.1 v hv.1 with h | h
    · exact ⟨v,hv,h,le_rfl⟩
    · exact ⟨u,hu,le_rfl,h⟩
  choose p hp using fun x => Cpo.complete (dir x)
  have below : ∀ x, p x ≤ x := fun x => (hp x).2 (fun {_} h => h.2)
  have nest : ∀ x y, S x ⊆ S y ∨ S y ⊆ S x := by
    intro x y
    by_cases h : S x ⊆ S y
    · exact Or.inl h
    obtain ⟨z,hz,nz⟩ := Set.not_subset.mp h
    right
    intro t ht
    rcases lin t ht.1 z hz.1 with tz|zt
    · exact ⟨ht.1,tz.trans hz.2⟩
    · exact (nz ⟨hz.1,zt.trans ht.2⟩).elim
  let f : End X :=
    { val := p
      mono := fun x y xy => (hp x).2 (fun {t} ht => (hp y).1 ⟨ht.1,le_trans ht.2 xy⟩)
      cont := by
        intro s x t hs hx h
        apply (hp x).2
        intro a ha
        obtain ⟨v,hv,av⟩ := small a ha.1 hs hx ha.2
        exact ((hp v).1 ⟨ha.1,av⟩).trans (h v hv)
      stable := by
        intro x y w z xw yw zx zy
        rcases nest x y with l|l
        · exact zx.trans ((hp x).2 fun {_} h =>
            (hp _).1 ⟨h.1,Cpo.m.lb xw yw h.2 (l h).2⟩)
        · exact zy.trans ((hp y).2 fun {_} h =>
            (hp _).1 ⟨h.1,Cpo.m.lb xw yw (l h).2 h.2⟩) }
  refine ⟨f,fun x hx => ⟨?_,fun h => le_antisymm (below x) ((hp x).1 ⟨h,le_rfl⟩)⟩⟩
  intro he
  obtain ⟨a,ha,xa⟩ := hx (dir x) (hp x) he.ge
  exact (le_antisymm (show a ≤ x from ha.2) xa) ▸ ha.1

theorem finite_chain (om : Omega (End X)) (cd : Compact d)
    (hs : ChainBelow d S) : S.Finite := by
  by_contra nf
  let T := S \ {d,Cpo.zero}
  have ti : T.Infinite := (show S.Infinite from nf).sdiff
    ((Set.finite_singleton _).insert _)
  let e := Set.Infinite.natEmbedding T ti
  let x := fun n => (e n).val
  have inj : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
  have cs : ∀ n, Compact (x n) ∧ x n ≤ d := fun n => hs.1 _ (e n).property.1
  apply no_all_codes om.2 (fun f => {n | f (x n) = x n})
  intro R
  let A := insert d (insert Cpo.zero (x '' R))
  have sm : ∀ a ∈ A, Compact a := by
    rintro _ (rfl|rfl|⟨n,_,rfl⟩)
    · exact cd
    · exact compact_zero
    · exact (cs n).1
  have ub : ∀ a ∈ A, a ≤ d := by
    rintro _ (rfl|rfl|⟨n,_,rfl⟩)
    · exact le_rfl
    · exact Cpo.bot _
    · exact (cs n).2
  have lin : ∀ a ∈ A, ∀ b ∈ A, a ≤ b ∨ b ≤ a := by
    rintro _ (rfl|rfl|⟨i,_,rfl⟩) z hz
    · exact Or.inr (ub z hz)
    · exact Or.inl (Cpo.bot _)
    rcases hz with rfl|rfl|⟨j,_,rfl⟩
    · exact Or.inl (cs i).2
    · exact Or.inr (Cpo.bot _)
    exact hs.2 _ (e i).property.1 _ (e j).property.1
  obtain ⟨f,hf⟩ := chain_map sm (Or.inr (Or.inl rfl)) lin
  have fd := (hf d cd).mpr (Or.inl rfl)
  have dir := (om.1 f).1
  have hl := (om.1 f).2
  obtain ⟨_,⟨g,hg,rfl⟩,gd⟩ :=
    cd (dir.image (Hom.app_mono d)) (Hom.point dir hl d) fd.ge
  have eq : g d = f d := le_antisymm (hg.2.1 d) (fd.le.trans gd)
  refine ⟨g,hg.1,Set.ext ?_⟩
  intro n
  change g (x n) = x n ↔ n ∈ R
  rw [Hom.agree hg.2 le_rfl (cs n).2 eq,hf _ (cs n).1]
  refine ⟨?_,fun hn => Or.inr (Or.inr ⟨n,hn,rfl⟩)⟩
  intro hn
  rcases hn with h|h|⟨j,hj,e⟩
  · exact ((e n).property.2 (Or.inl h)).elim
  · exact ((e n).property.2 (Or.inr h)).elim
  · exact inj e ▸ hj

theorem compact_min (om : Omega (End X)) (cs : ∀ x ∈ S, Compact x) (ne : S.Nonempty) :
    ∃ x, Minimal (· ∈ S) x := by
  refine min_from_sequences ?_ ne
  intro f hf lt
  have h : ChainBelow (f 0) (Set.range f) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact ⟨cs _ (hf i),lt.antitone (Nat.zero_le _)⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (le_total j i).imp (fun e => lt.antitone e) (fun e => lt.antitone e)
  have fr := finite_chain om (cs _ (hf 0)) h
  exact Set.infinite_univ ((fr.preimage (Set.injOn_of_injective lt.injective)).subset
    (fun i _ => ⟨i,rfl⟩))

theorem compact_max (om : Omega (End X)) (cd : Compact d)
    (cs : ∀ x ∈ S, Compact x ∧ x ≤ d) (ne : S.Nonempty) :
    ∃ x, Maximal (· ∈ S) x := by
  refine max_from_sequences ?_ ne
  intro f hf lt
  have h : ChainBelow d (Set.range f) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact cs _ (hf i)
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (le_total i j).imp (fun e => lt.monotone e) (fun e => lt.monotone e)
  have fr := finite_chain om cd h
  exact Set.infinite_univ ((fr.preimage (Set.injOn_of_injective lt.injective)).subset
    (fun i _ => ⟨i,rfl⟩))

theorem compact_below (alg : Algebraic X) (om : Omega (End X))
    (cd : Compact d) (ad : a ≤ d) : Compact a := by
  obtain ⟨k,ck,mx⟩ := compact_max om cd (S := Appr a)
    (fun _ h => ⟨h.1,h.2.trans ad⟩) (alg a).1.ne
  have ak : a ≤ k := by
    apply (alg a).2.2
    intro x hx
    obtain ⟨z,hz,l,r⟩ := (alg a).1.up ck hx
    exact r.trans (mx hz l)
  exact (le_antisymm ck.2 ak) ▸ ck.1

theorem min_upper (alg : Algebraic X) (om : Omega (End X))
    {x y w : X} (kx : Compact x) (ky : Compact y) (xw : x ≤ w) (yw : y ≤ w) :
    ∃ z, Mub x y z ∧ z ≤ w := by
  let S := {v | v ∈ Appr w ∧ x ≤ v ∧ y ≤ v}
  obtain ⟨a,ha,xa⟩ := kx (alg w).1 (alg w).2 xw
  obtain ⟨b,hb,yb⟩ := ky (alg w).1 (alg w).2 yw
  obtain ⟨v,hv,av,bv⟩ := (alg w).1.up ha hb
  obtain ⟨z,⟨hz,xz,yz⟩,mn⟩ := compact_min om (S := S) (fun _ g => g.1.1)
    ⟨v,hv,xa.trans av,yb.trans bv⟩
  refine ⟨z,⟨xz,yz,?_⟩,hz.2⟩
  intro u xu yu uz
  exact mn ⟨⟨compact_below alg om hz.1 uz,uz.trans hz.2⟩,xu,yu⟩ uz

end StableBifiniteness

end

/-! ## StableBifiniteness.Alternatives -/
noncomputable section
/-! Property M. Each minimal upper bound admits an independent binary
choice of output, detected by an approximant fixing two arguments. -/
universe u v
namespace StableBifiniteness
open Set
variable {X : Type u} [PartialOrder X] [Cpo X] {Y : Type v} [PartialOrder Y] [Cpo Y]
    {x y u v : X}

def localHom (φ : X → Y) (loc : ∀ w, ∃ f : X ⇒ₛ Y, ∀ a ≤ w, φ a = f a) : X ⇒ₛ Y where
  val := φ
  mono := by
    intro a w aw
    obtain ⟨f,hf⟩ := loc w
    rw [hf a aw,hf _ le_rfl]
    exact f.mono aw
  cont := by
    intro s a b hs ha h
    obtain ⟨f,hf⟩ := loc a
    rw [hf _ le_rfl]
    exact f.cont hs ha (fun x hx => (hf x (ha.1 hx)).ge.trans (h x hx))
  stable := by
    intro a b w z aw bw za zb
    obtain ⟨f,hf⟩ := loc w
    rw [hf _ ((Cpo.m.l aw bw).trans aw)]
    exact f.stable aw bw (za.trans (hf a aw).le) (zb.trans (hf b bw).le)

theorem approx_agree (alg : Algebraic (End X)) {f : End X} {s : Set X}
    (hs : s.Finite) (k : ∀ a ∈ s, Compact (f a)) :
    ∃ g ∈ Appr f, ∀ a ∈ s, f a = g a := by
  obtain ⟨dir,hl⟩ := alg f
  have lift : ∀ a ∈ s, ∃ g ∈ Appr f, f a ≤ g a := by
    intro a ha
    obtain ⟨_,⟨g,hg,rfl⟩,e⟩ := k a ha (dir.image (Hom.app_mono a))
      (Hom.point dir hl a) le_rfl
    exact ⟨g,hg,e⟩
  obtain ⟨g,hg,c⟩ := dir.choose_finite hs (fun a g => f a ≤ g a) lift
    (fun _ _ _ _ _ _ e l => l.trans (e.1 _))
  exact ⟨g,hg,fun a ha => le_antisymm (c a ha) (hg.2.1 a)⟩

theorem finite_mub (om : Omega (End X)) (kx : Compact x) (ky : Compact y) :
    {m | Mub x y m}.Finite := by
  classical
  by_contra nf
  let S := {m | Mub x y m}
  let e := Set.Infinite.natEmbedding S nf
  let v : ℕ → X := fun n => (e n).val
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have hv : ∀ n, Mub x y (v n) := fun n => (e n).property
  have ne : v 0 ≠ v 1 := fun eq => Nat.zero_ne_one (inj eq)
  have xy : ¬ x ≤ y := by
    intro l
    have eq : ∀ n, v n = y := fun n =>
      le_antisymm ((hv n).least l le_rfl (hv n).right) (hv n).right
    exact ne ((eq _).trans (eq _).symm)
  have yx : ¬ y ≤ x := by
    intro l
    have eq : ∀ n, v n = x := fun n =>
      le_antisymm ((hv n).least le_rfl l (hv n).left) (hv n).left
    exact ne ((eq _).trans (eq _).symm)
  apply no_all_codes om.2 (fun g => {n | g (v n) = v 0})
  intro R
  let on := fun w => ∃ n ∈ R, v n ≤ w
  let pick := fun w => if on w then v 0 else v 1
  have hm : ∀ w, Mub x y (pick w) := by
    intro w
    dsimp only [pick]
    split <;> exact hv _
  let φ := fun w => rect (x ⊓ₛ y) x y (pick w) (testBit kx w,testBit ky w)
  have loc : ∀ w, ∃ f : End X, ∀ t ≤ w, φ t = f t := by
    intro w
    refine ⟨twoSteps kx ky (hm w).left (hm w).right,?_⟩
    intro t tw
    dsimp only [φ]
    rw [twoSteps_app]
    by_cases xt : x ≤ t
    · rw [bitOn kx xt]
      by_cases yt : y ≤ t
      · have onew : on t ↔ on w :=
          ⟨fun ⟨n,hn,h⟩ => ⟨n,hn,h.trans tw⟩,fun ⟨n,hn,h⟩ =>
            ⟨n,hn,Cpo.m.least_mub (hv n) h tw xt yt⟩⟩
        have ew : pick t = pick w := by simp only [pick,onew]
        rw [ew]
      rw [bitOff ky yt]
      rfl
    rw [bitOff kx xt]
    cases testBit ky t <;> rfl
  let f := localHom φ loc
  have fx : f x = x := by
    change φ x = x
    dsimp only [φ]
    rw [bitOn kx le_rfl,bitOff ky yx]
    rfl
  have fy : f y = y := by
    change φ y = y
    dsimp only [φ]
    rw [bitOff kx xy,bitOn ky le_rfl]
    rfl
  have fv : ∀ n, f (v n) = pick (v n) := by
    intro n
    change φ (v n) = _
    dsimp only [φ]
    rw [bitOn kx (hv n).left,bitOn ky (hv n).right]
    rfl
  obtain ⟨g,hg,ge⟩ := approx_agree (f := f) om.1 ((Set.finite_singleton y).insert x)
    (by rintro _ (rfl|rfl); · rwa [fx]
        · rwa [fy])
  have gx := (ge x (Or.inl rfl)).symm.trans fx
  have gy := (ge y (Or.inr rfl)).symm.trans fy
  refine ⟨g,hg.1,Set.ext ?_⟩
  intro n
  have l := (hg.2.1 _).trans (fv n).le
  have eq : g (v n) = pick (v n) := le_antisymm l ((hm _).least
    (gx.ge.trans (g.mono (hv n).left)) (gy.ge.trans (g.mono (hv n).right)) l)
  have onv : on (v n) ↔ n ∈ R := by
    refine ⟨?_,fun e => ⟨n,e,le_rfl⟩⟩
    rintro ⟨i,hi,iv⟩
    have vi := (hv n).least (hv i).left (hv i).right iv
    exact inj (le_antisymm iv vi) ▸ hi
  change g (v n) = v 0 ↔ n ∈ R
  rw [eq]
  by_cases hr : n ∈ R
  · simp only [pick,ite_eq_left (onv.mpr hr),hr]
  · simp only [pick,ite_eq_right (fun h => hr (onv.mp h)),ne.symm,hr]

theorem propertyM (alg : Algebraic X) (om : Omega (End X)) : PropertyM X :=
  fun _ _ kx ky => ⟨finite_mub om kx ky, fun _ => min_upper alg om kx ky⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Finitary -/
noncomputable section
/-! The two-level maps giving the finite antichain implication in Section 2. -/
universe u
namespace StableBifiniteness
open Set
variable {X : Type u} [PartialOrder X] [Cpo X] {d b u v : X}

/-- In the interval with infinite middle and finite proper upper and lower
intervals, any fixed interior point has only finitely many exceptions
to the pair of equations a meet x = b, a join x = d. -/
theorem far_elements
    (lo : ∀ x, x < d → (Iic x).Finite)
    (hi : ∀ x, b < x → (Icc x d).Finite)
    {a : X} (ba : b < a) (ad : a < d) :
    ∀ T : Set X, T ⊆ Icc b d → T.Infinite →
    (T ∩ {x | b < x ∧ x < d ∧ Mub a x d ∧ a ⊓ₛ x = b}).Infinite := by
  intro T sub inf
  let F := {z | a ≤ z ∧ z < d}
  let G := {z | b < z ∧ z ≤ a}
  have ff : F.Finite := (hi a ba).subset (fun _ h => ⟨h.1,h.2.le⟩)
  have fg : G.Finite := (lo a ad).subset (fun _ h => h.2)
  have ff' := ff.biUnion (t := fun z => Iic z) fun _ hz => lo _ hz.2
  have fg' := fg.biUnion (t := fun z => Icc z d) fun _ hz => hi _ hz.1
  apply (inf.sdiff (ff'.union fg')).mono
  rintro x ⟨hx,hn⟩
  refine ⟨hx,?_⟩
  obtain ⟨bx,xd⟩ := sub hx
  have noSup : ∀ z, a ≤ z → z < d → ¬ x ≤ z :=
    fun z az zd xz => hn (Or.inl (Set.mem_iUnion₂.mpr ⟨z,⟨az,zd⟩,xz⟩))
  have noInf : ∀ z, b < z → z ≤ a → ¬ z ≤ x :=
    fun z bz za zx => hn (Or.inr (Set.mem_iUnion₂.mpr ⟨z,⟨bz,za⟩,zx,xd⟩))
  have xb : ¬ x ≤ b := fun e => noSup a le_rfl ad (e.trans ba.le)
  have dx : ¬ d ≤ x := fun e => noInf a ba le_rfl (ad.le.trans e)
  refine ⟨lt_of_le_not_ge bx xb,lt_of_le_not_ge xd dx,⟨ad.le,xd,?_⟩,?_⟩
  · intro z az xz zd
    by_contra n
    exact noSup z az (lt_of_le_not_ge zd n) xz
  · have l := Cpo.m.lb ad.le xd ba.le bx
    apply le_antisymm _ l
    by_contra n
    exact noInf _ (lt_of_le_not_ge l n) (Cpo.m.l ad.le xd) (Cpo.m.r ad.le xd)

/-- A comparison of two-level maps. Both maps have the same threshold. -/
theorem threshold_le (k : Compact d) {a r s t : X}
    (l : a ≤ r) (h : s ≤ t) (rt : r ≤ t) (e : r ⊓ₛ s = a) :
    threshold k l ≤ threshold k h := by
  have av := e.ge.trans (Cpo.m.r rt h)
  constructor
  · intro x
    by_cases dx : d ≤ x
    · rw [high k l dx,high k h dx]
      exact rt
    rw [low k l dx,low k h dx]
    exact av
  intro x y z xy zy zx
  by_cases dx : d ≤ x
  · rw [high k l dx]
    rwa [high k l (dx.trans xy)] at zy
  rw [low k l dx]
  by_cases dy : d ≤ y
  · rw [high k l dy] at zy
    rw [low k h dx] at zx
    exact (Cpo.m.lb rt h zy zx).trans e.le
  rwa [low k l dy] at zy

theorem threshold_mub (k : Compact d) {a : X} (bu : b ≤ u) (bv : b ≤ v)
    (m : Mub u v d) (ad : a ≤ d) (ua : u ⊓ₛ a = b) (va : v ⊓ₛ a = b) :
    Mub (threshold k bu) (threshold k bv) (threshold k ad) := by
  refine ⟨threshold_le k bu ad m.left ua,threshold_le k bv ad m.right va,?_⟩
  intro f uf vf fh
  have fd : d ≤ f d := m.least ((high k bu le_rfl).ge.trans (uf.1 d))
    ((high k bv le_rfl).ge.trans (vf.1 d)) ((fh.1 d).trans (high k ad le_rfl).le)
  apply Hom.below le_rfl fh
  intro x
  by_cases dx : d ≤ x
  · exact (high k ad dx).le.trans (fd.trans (f.mono dx))
  have ez : ¬ d ≤ Cpo.zero := fun l => dx (l.trans (Cpo.bot _))
  have t := fh.2 (Cpo.bot d) (ad.trans fd) (low k ad ez).ge
  exact (low k ad dx).le.trans (t.trans (f.mono (Cpo.bot x)))

theorem finitary (alg : Algebraic X) (om : Omega (End X)) (mm : PropertyM (End X)) :
    Finitary X := by
  intro k ck
  by_contra ni
  let S := {x : X | Compact x ∧ (Iic x).Infinite}
  obtain ⟨d,⟨cd,inf⟩,mn⟩ := compact_min om (S := S) (fun _ g => g.1) ⟨k,ck,ni⟩
  have lo : ∀ x, x < d → (Iic x).Finite := by
    intro x xd
    by_contra h
    exact xd.not_ge (mn ⟨compact_below alg om cd xd.le,h⟩ xd.le)
  let T := {b : X | b ≤ d ∧ (Icc b d).Infinite}
  have t0 : Cpo.zero ∈ T := ⟨Cpo.bot _,inf.mono (fun _ x => ⟨Cpo.bot _,x⟩)⟩
  obtain ⟨b,⟨bd,bi⟩,mx⟩ := compact_max om cd (S := T)
    (fun _ h => ⟨compact_below alg om cd h.1,h.1⟩) ⟨_,t0⟩
  have hi : ∀ x, b < x → (Icc x d).Finite := by
    intro x bx
    by_contra h
    obtain ⟨r,xr,rd⟩ := (show (Icc x d).Infinite from h).nonempty
    exact bx.not_ge (mx ⟨xr.trans rd,h⟩ bx.le)
  obtain ⟨u,⟨bu,ud⟩,nu⟩ := (bi.sdiff ((Set.finite_singleton d).insert b)).nonempty
  have bu' := lt_of_le_of_ne bu (fun e => nu (Or.inl e.symm))
  have ud' := lt_of_le_of_ne ud (fun e => nu (Or.inr e))
  let F := fun a => {x | b < x ∧ x < d ∧ Mub a x d ∧ a ⊓ₛ x = b}
  have fu : (F u).Infinite :=
    (far_elements lo hi bu' ud' _ (Set.Subset.refl _) bi).mono Set.inter_subset_right
  obtain ⟨v,bv,vd,m,_⟩ := fu.nonempty
  have common : (F u ∩ F v).Infinite :=
    far_elements lo hi bv vd _ (fun _ h => ⟨h.1.le,h.2.1.le⟩) fu
  have cb := compact_below alg om cd bd
  have sm := (mm (threshold_compact cd bu cb (compact_below alg om cd ud))
    (threshold_compact cd bv.le cb (compact_below alg om cd vd.le))).1
  apply common
  apply (sm.image (fun f : End X => f Cpo.zero)).subset
  intro a ha
  have ad := ha.1.2.1
  have dn : ¬ d ≤ Cpo.zero := fun e => ad.not_ge (e.trans (Cpo.bot _))
  exact ⟨threshold cd ad.le,threshold_mub cd bu bv.le m ad.le
    ha.1.2.2.2 ha.2.2.2.2,low cd ad.le dn⟩

theorem good_of_iterates (a : Omega X) (b : Omega (End X))
    (c : Omega (End (End X))) : Good X :=
  ⟨a.1,propertyM a.1 b,finitary a.1 b (propertyM b.1 c)⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.FiniteClosure -/
noncomputable section
/-! The intrinsic test excludes every infinite finitely generated closure. -/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {B : Set D}

def LocallyFinite (D : Type u) [PartialOrder D] [Cpo D] :=
  ∀ S : Set D, S.Finite → (∀ x ∈ S, Compact x) →
    ∃ B, Closed Cpo.zero B ∧ B.Finite ∧ (∀ x ∈ B, Compact x) ∧ S ⊆ B

theorem locally_of_finite (g : Good D)
    (finiteness : ∀ B : Set D, Closed Cpo.zero B → (∀ x ∈ B, Compact x) →
      Generated Cpo.zero B → B.Finite) : LocallyFinite D := by
  intro S f hs
  let B := {x | ∀ A, Closed Cpo.zero A → S ⊆ A → x ∈ A}
  have sb : S ⊆ B := fun _ h _ _ s => s h
  have cl : Closed Cpo.zero B :=
    ⟨fun _ c _ => c.base,fun _ _ => Cpo.bot _,
      fun _ _ y l r A c s => c.down (y A c s) l r,
      fun _ _ _ x y m A c s => c.join (x A c s) (y A c s) m⟩
  have gen : Generated Cpo.zero B := ⟨S,f,sb,fun A c s _ h => h A c s⟩
  have ck : Closed Cpo.zero {x : D | Compact x} :=
    ⟨compact_zero,fun _ _ => Cpo.bot _,fun _ _ k _ l => g.fin.below g.alg k l,
      fun _ _ _ h k m => compact_mub g.alg h k m⟩
  have sub : ∀ x ∈ B, Compact x := fun _ h => h _ ck (fun _ e => hs _ e)
  exact ⟨B,cl,finiteness B cl sub gen,sub,sb⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Bifinite -/
noncomputable section
/-! From finite closed subsets to the full set of finite stable projections.
This uses the stable-order definition of Amadio and Curien 12.4.2–3. -/
universe u
namespace StableBifiniteness
open Set
variable {D : Type u} [PartialOrder D] [Cpo D] {p q : End D} {x y : D}

def Projections (D : Type u) [PartialOrder D] [Cpo D] : Set (End D) :=
  {p | p ≤ Hom.ident D ∧ (Set.range p.val).Finite}

def StableBifinite (D : Type u) [PartialOrder D] [Cpo D] :=
  Asc (Projections D) ∧ IsLUB (Projections D) (Hom.ident D)

def SB (D : Type u) [PartialOrder D] [Cpo D] := Omega D ∧ StableBifinite D

theorem subid_fixed (h : p ≤ Hom.ident D) (l : y ≤ p x) : p y = y :=
  le_antisymm (h.1 y) (h.2 (l.trans (h.1 x)) l le_rfl)

theorem image_compact (h : p ∈ Projections D) (x : D) : Compact (p x) := by
  intro s z hs l u
  have pz : p x ≤ p z := (subid_fixed h.1 (le_refl (p x))).ge.trans (p.mono u)
  obtain ⟨_,⟨v,hv,rfl⟩,k⟩ := (hs.image p.mono).max
    (h.2.subset (Set.image_subset_range _ _))
  exact ⟨v,hv,pz.trans (((p.lub hs l).unique k).le.trans (h.1.1 v))⟩

theorem upper_projection (l : p ≤ Hom.ident D) (r : q ≤ Hom.ident D)
    (e : ∀ a ∈ Set.range p.val, q a = a) : p ≤ q :=
  Hom.below l r fun x => (e (p x) ⟨x,rfl⟩).ge.trans (q.mono (l.1 x))

theorem approximating (g : Good D) (f : LocallyFinite D)
    (S : Set D) (fs : S.Finite) (k : ∀ a ∈ S, Compact a) :
    ∃ p ∈ Projections D, ∀ x ∈ S, p x = x := by
  obtain ⟨B,c,fb,ks,s⟩ := f S fs k
  obtain ⟨p,l,_,fix,det⟩ := realize_closed g c ks compact_zero
  have id : clip compact_zero = Hom.ident D := Hom.ext (fun x => clip_fix _ (Cpo.bot x))
  rw [id] at l
  have inB : ∀ x, p x ∈ B := by
    intro x
    have sub : Appr (p x) ⊆ B := fun _ h => det _ h.1 (subid_fixed l h.2)
    obtain ⟨v,hv,t⟩ := (g.alg (p x)).1.max (fb.subset sub)
    exact t.unique (g.alg (p x)).2 ▸ sub hv
  exact ⟨p,⟨l,fb.subset (by rintro _ ⟨x,rfl⟩; exact inB x)⟩,fun _ h => fix _ (s h)⟩

theorem bifinite_of_closed (g : Good D) (f : LocallyFinite D) : StableBifinite D := by
  have a : Asc (Projections D) := by
    constructor
    · obtain ⟨p,hp,_⟩ := approximating g f ∅ Set.finite_empty (fun _ h => h.elim)
      exact ⟨p,hp⟩
    intro p q hp hq
    let S := Set.range p.val ∪ Set.range q.val
    have k : ∀ a ∈ S, Compact a := by
      rintro _ (⟨x,rfl⟩|⟨x,rfl⟩)
      · exact image_compact hp x
      · exact image_compact hq x
    obtain ⟨r,hr,e⟩ := approximating g f S (hp.2.union hq.2) k
    exact ⟨r,hr,upper_projection hp.1 hr.1 (fun v h => e _ (Or.inl h)),
      upper_projection hq.1 hr.1 (fun v h => e _ (Or.inr h))⟩
  obtain ⟨t,lt⟩ := Cpo.complete a
  have ti := lt.2 (show Hom.ident D ∈ upperBounds (Projections D) from fun _ h => h.1)
  have it : Hom.ident D ≤ t := by
    apply Hom.below le_rfl ti
    intro x
    apply (g.alg x).2.2
    intro d hd
    obtain ⟨p,hp,e⟩ := approximating g f {d} (Set.finite_singleton _)
      (by rintro _ rfl; exact hd.1)
    exact (e d rfl).ge.trans ((p.mono hd.2).trans ((lt.1 hp).1 x))
  exact ⟨a,le_antisymm ti it ▸ lt⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Families -/
noncomputable section
/-! Countable directed families of finite stable projections. -/
universe u
namespace StableBifiniteness
open Set
variable {X : Type u} [PartialOrder X] [Cpo X] {S : Set (End X)}

structure Approximates (S : Set (End X)) : Prop where
  asc : Asc S
  count : S.Countable
  finite : S ⊆ Projections X
  cover : ∀ (x b : X), (∀ p ∈ S, p x ≤ b) → x ≤ b

namespace Approximates
variable (p : Approximates S)
include p

theorem point (x : X) : IsLUB (Hom.app x '' S) x := by
  constructor
  · rintro _ ⟨f,hf,rfl⟩
    exact (p.finite hf).1.1 _
  intro b hb
  exact p.cover x b (fun f hf => hb ⟨f,hf,rfl⟩)

theorem hit {x : X} (k : Compact x) : ∃ f ∈ S, f x = x := by
  obtain ⟨_,⟨f,hf,rfl⟩,e⟩ := k (p.asc.image (Hom.app_mono x)) (p.point x) le_rfl
  exact ⟨f,hf,le_antisymm ((p.finite hf).1.1 x) e⟩

theorem omega : Omega X := by
  constructor
  · intro x
    have sub : Hom.app x '' S ⊆ Appr x := by
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨image_compact (p.finite hf) _,(p.finite hf).1.1 _⟩
    obtain ⟨d,l⟩ := And.intro (p.asc.image (Hom.app_mono x)) (p.point x)
    refine ⟨⟨d.ne.mono sub,?_⟩,fun {_} h => h.2,fun {_} h => l.2 (fun {_} e => h (sub e))⟩
    intro a b ha hb
    obtain ⟨v,hv,av⟩ := ha.1 d l ha.2
    obtain ⟨w,hw,bw⟩ := hb.1 d l hb.2
    obtain ⟨z,hz,vz,wz⟩ := d.up hv hw
    exact ⟨z,sub hz,av.trans vz,bw.trans wz⟩
  have c := p.count.biUnion (t := fun f _ => Set.range f.val)
    (fun _ h => (p.finite h).2.countable)
  apply Set.Countable.mono _ c
  intro x k
  obtain ⟨f,hf,e⟩ := p.hit k
  exact Set.mem_iUnion₂.mpr ⟨f,hf,x,e⟩

theorem finitary : Finitary X := by
  intro x k
  obtain ⟨f,hf,e⟩ := p.hit k
  exact (p.finite hf).2.subset fun y h => ⟨y,fixed_below (p.finite hf).1 h e⟩

theorem bifinite : StableBifinite X := by
  have dir : Asc (Projections X) := by
    refine ⟨p.asc.ne.mono p.finite,?_⟩
    intro a b ha hb
    let T := Set.range a.val ∪ Set.range b.val
    have k : ∀ x ∈ T, Compact x := by
      rintro _ (⟨x,rfl⟩|⟨x,rfl⟩)
      · exact image_compact ha x
      · exact image_compact hb x
    have up : ∀ x ∈ T, ∃ f ∈ S, x ≤ f x := by
      intro x hx
      obtain ⟨f,hf,e⟩ := p.hit (k x hx)
      exact ⟨f,hf,e.ge⟩
    obtain ⟨f,hf,h⟩ := p.asc.choose_finite (ha.2.union hb.2) (fun x f => x ≤ f x)
      up (fun x _ _ _ _ _ l a => a.trans (l.1 x))
    have l := p.finite hf
    have fix : ∀ x ∈ T, f x = x := fun x hx => le_antisymm (l.1.1 x) (h x hx)
    exact ⟨f,l,upper_projection ha.1 l.1 (fun x e => fix _ (Or.inl e)),
      upper_projection hb.1 l.1 (fun x e => fix _ (Or.inr e))⟩
  have top := Hom.lub_of_point (h := Hom.ident X) p.asc p.point
  exact ⟨dir,fun _ h => h.1,fun _ h => top.2 fun _ e => h (p.finite e)⟩

theorem sb : SB X := ⟨p.omega,p.bifinite⟩
end Approximates

theorem SB.family (h : SB X) : Approximates (Projections X) := by
  refine ⟨h.2.1,?_,Set.Subset.refl _,?_⟩
  · let K := {x : X | Compact x}
    let F := {t : Set X | t.Finite ∧ t ⊆ K}
    have ct : F.Countable := Set.countable_ofPred_finite_subset h.1.2
    let := ct.to_subtype
    let r : Projections X → F := fun p =>
      ⟨Set.range p.val.val,p.property.2,by rintro _ ⟨x,rfl⟩; exact image_compact p.property x⟩
    have l : ∀ a b : Projections X, r a = r b → a.val ≤ b.val := by
      intro a b e
      apply upper_projection a.property.1 b.property.1
      intro x hx
      have eq : Set.range a.val.val = Set.range b.val.val := congrArg Subtype.val e
      rw [eq] at hx
      obtain ⟨y,rfl⟩ := hx
      exact subid_fixed b.property.1 le_rfl
    exact Set.countable_coe_iff.mp (Function.Injective.countable (f := r)
      (fun a b e => Subtype.ext (le_antisymm (l a b e) (l b a e.symm))))
  intro x b k
  exact (Hom.point h.2.1 h.2.2 x).2 (by rintro _ ⟨f,hf,rfl⟩; exact k f hf)

theorem finite_sb (X : Type u) [PartialOrder X] [Cpo X] [Finite X] : SB X := by
  let f := Hom.ident X
  have h : Approximates {f} := by
    refine ⟨⟨⟨f,rfl⟩,?_⟩,(Set.finite_singleton f).countable,?_,fun x _ p => p f rfl⟩
    · rintro _ _ rfl rfl
      exact ⟨f,rfl,le_rfl,le_rfl⟩
    rintro _ rfl
    exact ⟨le_rfl,Set.finite_range _⟩
  exact h.sb

end StableBifiniteness

end

/-! ## StableBifiniteness.Preservation -/
noncomputable section
/-! Products and stable function spaces of countably based stable
bifinites. This proves the closure direction of the classification. -/
universe u v w
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} {Z : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [Cpo X] [Cpo Y] [Cpo Z]
    {p r : End X} {q s : End Y}

theorem double_family (a : SB X) (b : SB Y) (F : End X → End Y → End Z)
    (mono : ∀ {p r q s}, p ≤ r → q ≤ s → F p q ≤ F r s)
    (fin : ∀ p ∈ Projections X, ∀ q ∈ Projections Y, F p q ∈ Projections Z)
    (cover : ∀ z w, (∀ p ∈ Projections X, ∀ q ∈ Projections Y, F p q z ≤ w) → z ≤ w) :
    SB Z := by
  let S := (Projections X) ×ˢ (Projections Y)
  let T := (fun x : End X × End Y => F x.1 x.2) '' S
  have asc : Asc S := by
    obtain ⟨p,hp⟩ := a.2.1.ne
    obtain ⟨q,hq⟩ := b.2.1.ne
    refine ⟨⟨(p,q),hp,hq⟩,?_⟩
    intro f g hf hg
    obtain ⟨r,hr,fr,gr⟩ := a.2.1.up hf.1 hg.1
    obtain ⟨s,hs,fs,gs⟩ := b.2.1.up hf.2 hg.2
    exact ⟨(r,s),⟨hr,hs⟩,⟨fr,fs⟩,⟨gr,gs⟩⟩
  have ct : S.Countable := a.family.count.prod b.family.count
  have h : Approximates T := by
    refine ⟨asc.image (fun _ _ l => mono l.1 l.2),ct.image _,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact fin _ hx.1 _ hx.2
    intro z w l
    exact cover z w (fun p hp q hq => l _ ⟨(p,q),⟨hp,hq⟩,rfl⟩)
  exact h.sb

def factorProd (p : End X) (q : End Y) : End (X × Y) :=
  (p.comp Hom.fst).pair (q.comp Hom.snd)

theorem SB.prod (a : SB X) (b : SB Y) : SB (X × Y) := by
  apply double_family a b factorProd
  · intro p r q s pr qs
    exact ⟨fun z => ⟨pr.1 _,qs.1 _⟩,fun _ _ _ l h g =>
      ⟨pr.2 l.1 h.1 g.1,qs.2 l.2 h.2 g.2⟩⟩
  · intro p hp q hq
    refine ⟨⟨fun x => ⟨hp.1.1 _,hq.1.1 _⟩,
      fun _ _ _ l h g => ⟨hp.1.2 l.1 h.1 g.1,hq.1.2 l.2 h.2 g.2⟩⟩,?_⟩
    let := hp.2.to_subtype
    let := hq.2.to_subtype
    let := Fintype.ofFinite (Set.range p.val)
    let := Fintype.ofFinite (Set.range q.val)
    let f := fun z : Set.range p.val × Set.range q.val => (z.1.val,z.2.val)
    apply (Set.finite_range f).subset
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨(⟨_,x,rfl⟩,⟨_,y,rfl⟩),rfl⟩
  intro z w l
  obtain ⟨p,hp⟩ := a.2.1.ne
  obtain ⟨q,hq⟩ := b.2.1.ne
  exact ⟨a.family.cover _ _ (fun r hr => (l r hr q hq).1),
    b.family.cover _ _ (fun s hs => (l p hp s hs).2)⟩

def sandwich (p : End X) (q : End Y) : End (X ⇒ₛ Y) :=
  (Hom.post q).comp (Hom.pre p)

theorem sandwich_mono (pr : p ≤ r) (qs : q ≤ s) : sandwich p q ≤ sandwich r s := by
  have pre : (Hom.pre p : End (X ⇒ₛ Y)) ≤ Hom.pre r := by
    refine ⟨fun f => Hom.post_mono f pr,?_⟩
    intro f g h fg a b
    apply Hom.below b (Hom.post_mono f pr)
    intro x
    exact fg.2 (pr.1 x) (b.1 x) (a.1 x)
  have post : (Hom.post q : End (X ⇒ₛ Y)) ≤ Hom.post s := by
    refine ⟨fun f => Hom.pre_mono f qs,?_⟩
    intro f g h fg a b
    apply Hom.below b (Hom.pre_mono f qs)
    intro x
    exact qs.2 (fg.1 x) (a.1 x) (b.1 x)
  exact (Hom.post_mono _ pre).trans (Hom.pre_mono _ post)

theorem sandwich_finite (hp : p ∈ Projections X) (hq : q ∈ Projections Y) :
    sandwich p q ∈ Projections (X ⇒ₛ Y) := by
  classical
  have eq : sandwich (Hom.ident X) (Hom.ident Y) = Hom.ident (X ⇒ₛ Y) := by
    apply Hom.ext
    intro f
    exact Hom.ext fun _ => rfl
  refine ⟨(sandwich_mono hp.1 hq.1).trans eq.le,?_⟩
  let := hp.2.to_subtype
  let := hq.2.to_subtype
  let := Fintype.ofFinite (Set.range p.val)
  let := Fintype.ofFinite (Set.range q.val)
  let F := fun g : Set.range p.val → Set.range q.val =>
    fun x => (g ⟨p x,x,rfl⟩).val
  apply Set.Finite.of_finite_image (f := fun f : X ⇒ₛ Y => f.val) _
    (by intro f _ g _ e; exact Hom.ext (congrFun e))
  apply (Set.finite_range F).subset
  rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
  exact ⟨fun x => ⟨_,f x.val,rfl⟩,rfl⟩

theorem SB.arrow (a : SB X) (b : SB Y) : SB (X ⇒ₛ Y) := by
  apply double_family a b sandwich (fun h k => sandwich_mono h k)
    (fun _ h _ k => sandwich_finite h k)
  intro f g l
  have fg : ∀ x, f x ≤ g x := by
    intro x
    apply f.cont (a.2.1.image (Hom.app_mono x)) (a.family.point x)
    rintro _ ⟨p,hp,rfl⟩
    exact b.family.cover _ _ (fun q hq => (l p hp q hq).1 x)
  refine ⟨fg,?_⟩
  intro x y z xy zy zx
  have dir := a.2.1
  have gx := g.mono xy
  have bound : (f y ⊓ₛ g x) ≤ f x := by
    let U := Hom.app y '' Projections X
    have du : Asc U := dir.image (Hom.app_mono y)
    have lu : IsLUB U y := a.family.point y
    rw [Cpo.m.swap (fg y) gx]
    apply Cpo.continuous (du.image f.mono) (f.lub du lu) (fg y) gx
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change (g x ⊓ₛ f (p y)) ≤ f x
    have fy := f.mono (show p y ≤ y from hp.1.1 y)
    have v := fy.trans (fg y)
    have ds := b.2.1.image (Hom.app_mono (f (p y)))
    apply Cpo.continuous ds (b.family.point (f (p y))) v gx
    rintro _ ⟨q,hq,rfl⟩
    have ly : q (f (p y)) ≤ g y := (l p hp q hq).1 y
    have t := (l p hp q hq).2 xy (Cpo.m.r gx ly) (Cpo.m.l gx ly)
    exact t.trans ((sandwich_finite hp hq).1.1 f |>.1 x)
  exact (Cpo.m.lb (fg y) gx zy zx).trans bound

end StableBifiniteness

end

/-! ## StableBifiniteness.Transport -/
noncomputable section
/-! Invariance under order isomorphisms. -/
universe u v
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]

def orderIso (f : X → Y) (onto : Function.Surjective f)
    (le : ∀ a b, f a ≤ f b ↔ a ≤ b) : X ≃o Y where
  toEquiv := Equiv.ofBijective f ⟨fun a b h => le_antisymm ((le a b).mp h.le)
    ((le b a).mp h.ge),onto⟩
  map_rel_iff' := le _ _

theorem iso_lub (e : X ≃o Y) {s : Set X} {x : X} (l : IsLUB s x) :
    IsLUB (e '' s) (e x) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact e.monotone (l.1 hv)
  intro t ht
  have h : e.symm t ∈ upperBounds s := by
    intro v hv
    exact (e.symm_apply_apply v).ge.trans (e.symm.monotone (ht ⟨v,hv,rfl⟩))
  exact (e.monotone (l.2 h)).trans (e.apply_symm_apply t).le

theorem iso_compact (e : X ≃o Y) {x : X} (h : Compact x) : Compact (e x) := by
  intro s y hs l ey
  obtain ⟨_,⟨v,hv,rfl⟩,xv⟩ := h (hs.image e.symm.monotone) (iso_lub e.symm l)
    ((e.symm_apply_apply x).ge.trans (e.symm.monotone ey))
  exact ⟨v,hv,(e.monotone xv).trans (e.apply_symm_apply _).le⟩

theorem omega_iso (e : X ≃o Y) (h : Omega X) : Omega Y := by
  constructor
  · intro y
    have eq : Appr y = e '' Appr (e.symm y) := by
      ext v
      refine ⟨fun g => ⟨e.symm v,⟨iso_compact e.symm g.1,e.symm.monotone g.2⟩,
        e.apply_symm_apply v⟩,?_⟩
      rintro ⟨u,hu,rfl⟩
      exact ⟨iso_compact e hu.1,(e.monotone hu.2).trans (e.apply_symm_apply y).le⟩
    rw [eq]
    obtain ⟨a,l⟩ := h.1 (e.symm y)
    have b := iso_lub e l
    rw [e.apply_symm_apply] at b
    exact ⟨a.image e.monotone,b⟩
  apply Set.Countable.mono _ (Set.Countable.image h.2 e)
  intro y hy
  exact ⟨e.symm y,iso_compact e.symm hy,e.apply_symm_apply y⟩

variable [Cpo X] [Cpo Y]

def isoHom (e : X ≃o Y) : X ⇒ₛ Y where
  val := e
  mono := e.monotone
  cont := fun _ _ _ _ l h => (iso_lub e l).2 (by rintro _ ⟨v,hv,rfl⟩; exact h _ hv)
  stable := by
    intro a b w y aw bw ya yb
    have k := Cpo.m.lb aw bw
      ((e.symm.monotone ya).trans (e.symm_apply_apply _).le)
      ((e.symm.monotone yb).trans (e.symm_apply_apply _).le)
    exact (e.apply_symm_apply y).ge.trans (e.monotone k)

def conjugate (e : X ≃o Y) (f : End X) : End Y :=
  (isoHom e).comp (f.comp (isoHom e.symm))

theorem conjugate_back (e : X ≃o Y) (f : End X) :
    conjugate e.symm (conjugate e f) = f := by
  apply Hom.ext
  intro x
  change e.symm (e (f (e.symm (e x)))) = f x
  rw [e.symm_apply_apply,e.symm_apply_apply]

theorem conjugate_mono (e : X ≃o Y) : Monotone (conjugate e) :=
  fun _ _ h => Hom.post_mono _ (Hom.pre_mono _ h)

def endIso (e : X ≃o Y) : End X ≃o End Y :=
  orderIso (conjugate e) (fun g => ⟨conjugate e.symm g,conjugate_back e.symm g⟩)
    (fun f g => ⟨fun h => (conjugate_back e f).ge.trans
      ((conjugate_mono e.symm h).trans (conjugate_back e g).le),fun l => conjugate_mono e l⟩)

end StableBifiniteness

end

/-! ## StableBifiniteness.Minimum -/
noncomputable section
/-! The two conventions for stability.  Minimum inputs are quantified
over all requests, including noncompact ones (Definition 12.2.1). -/
universe u v w
namespace StableBifiniteness
open Set

def LeastInputs {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] (f : X → Y) :=
  ∀ x b, b ≤ f x → ∃ a, a ≤ x ∧ b ≤ f a ∧ ∀ t, t ≤ x → b ≤ f t → a ≤ t

def CompactDCC (X : Type u) [PartialOrder X] :=
  ∀ S : Set X, (∀ x ∈ S, Compact x) → S.Nonempty → ∃ x, Minimal (· ∈ S) x

inductive Convention
  | cm
  | minimum

variable {X : Type u} {Y : Type v} {Z : Type w} [PartialOrder X] [PartialOrder Y]
  [PartialOrder Z] [Cpo X] [Cpo Y] [Cpo Z] {m : Convention}

def Allowed (m : Convention) (f : X ⇒ₛ Y) := m = .minimum → LeastInputs f.val

omit [Cpo Y] in
theorem LeastInputs.stable {f : X → Y} (h : LeastInputs f) (mono : Monotone f)
    {x y w : X} {z : Y} (l : x ≤ w) (r : y ≤ w) (a : z ≤ f x) (b : z ≤ f y) :
    z ≤ f (x ⊓ₛ y) := by
  obtain ⟨v,_,zv,least⟩ := h w z (a.trans (mono l))
  exact zv.trans (mono (Cpo.m.lb l r (least x l a) (least y r b)))

theorem allowed_id : Allowed m (Hom.ident X) :=
  fun _ _ b h => ⟨b,h,le_rfl,fun _ _ k => k⟩

theorem allowed_const (b : Y) : Allowed m (Hom.const X b) :=
  fun _ _ _ h => ⟨Cpo.zero,Cpo.bot _,h,fun _ _ _ => Cpo.bot _⟩

theorem allowed_fst : Allowed m (Hom.fst : X × Y ⇒ₛ X) :=
  fun _ _ b h => ⟨(b,Cpo.zero),⟨h,Cpo.bot _⟩,le_rfl,fun _ _ k => ⟨k,Cpo.bot _⟩⟩

theorem allowed_snd : Allowed m (Hom.snd : X × Y ⇒ₛ Y) :=
  fun _ _ b h => ⟨(Cpo.zero,b),⟨Cpo.bot _,h⟩,le_rfl,fun _ _ k => ⟨Cpo.bot _,k⟩⟩

theorem Allowed.comp {f : X ⇒ₛ Y} {g : Y ⇒ₛ Z} (u : Allowed m g) (v : Allowed m f) :
    Allowed m (g.comp f) := by
  intro c x b h
  obtain ⟨t,tx,bt,least⟩ := u c (f x) b h
  obtain ⟨a,ax,ta,small⟩ := v c x t tx
  exact ⟨a,ax,bt.trans (g.mono ta),fun s sx bs => small s sx (least _ (f.mono sx) bs)⟩

theorem allowed_iso (e : X ≃o Y) : Allowed m (isoHom e) := by
  intro _ x b h
  exact ⟨e.symm b,(e.symm.monotone h).trans (e.symm_apply_apply _).le,
    (e.apply_symm_apply b).ge,fun t _ l => (e.symm.monotone l).trans (e.symm_apply_apply _).le⟩

theorem allowed_threshold {k : X} {a b : Y} (c : Compact k) (h : a ≤ b) :
    Allowed m (threshold c h) := by
  intro _ x y l
  by_cases ya : y ≤ a
  · refine ⟨Cpo.zero,Cpo.bot _,?_,fun _ _ _ => Cpo.bot _⟩
    by_cases e : k ≤ Cpo.zero
    · exact (ya.trans h).trans (high c h e).ge
    exact ya.trans (low c h e).ge
  have hit : ∀ z, y ≤ threshold c h z → k ≤ z := by
    intro z hz
    by_contra n
    exact ya (hz.trans (low c h n).le)
  have kx := hit _ l
  exact ⟨k,kx,(l.trans (high c h kx).le).trans (high c h le_rfl).ge,fun _ _ => hit _⟩

theorem fcompact_witness (f : X ⇒ₛ Y) (alg : Algebraic X) {x : X} {b : Y}
    (cb : Compact b) (h : b ≤ f x) : ∃ a, Compact a ∧ a ≤ x ∧ b ≤ f a := by
  obtain ⟨d,l⟩ := alg x
  obtain ⟨_,⟨a,ha,rfl⟩,e⟩ := cb (d.image f.mono) (f.lub d l) h
  exact ⟨a,ha.1,ha.2,e⟩

theorem least_compact (f : X ⇒ₛ Y) (alg : Algebraic X) (dcc : CompactDCC X)
    {x : X} {b : Y} (cb : Compact b) (h : b ≤ f x) :
    ∃ a, a ≤ x ∧ b ≤ f a ∧ ∀ t, t ≤ x → b ≤ f t → a ≤ t := by
  let S := {a | Compact a ∧ a ≤ x ∧ b ≤ f a}
  have n : S.Nonempty := fcompact_witness f alg cb h
  obtain ⟨a,⟨_,ax,fa⟩,mn⟩ := dcc S (fun _ e => e.1) n
  refine ⟨a,ax,fa,?_⟩
  intro t tx ft
  obtain ⟨c,k,cm,bc⟩ := fcompact_witness f alg cb (f.stable ax tx fa ft)
  have ca := cm.trans (Cpo.m.l ax tx)
  exact (mn ⟨k,ca.trans ax,bc⟩ ca).trans (cm.trans (Cpo.m.r ax tx))

/-- Proposition 12.2.3, in the direction used to identify the two full categories. -/
theorem least_of_dcc (a : Algebraic X) (b : Algebraic Y) (d : CompactDCC X) (f : X ⇒ₛ Y) :
    LeastInputs f.val := by
  intro x y h
  choose l hl hf mn using fun c : Appr y =>
    least_compact f a d c.property.1 (c.property.2.trans h)
  have dir : Asc (Set.range l) := by
    obtain ⟨q,hq⟩ := (b y).1.ne
    refine ⟨⟨_,⟨⟨q,hq⟩,rfl⟩⟩,?_⟩
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    obtain ⟨w,hw,uw,vw⟩ := (b y).1.up u.property v.property
    let i : Appr y := ⟨w,hw⟩
    exact ⟨l i,⟨i,rfl⟩,mn u _ (hl i) (uw.trans (hf i)),mn v _ (hl i) (vw.trans (hf i))⟩
  obtain ⟨w,lw⟩ := Cpo.complete dir
  refine ⟨w,lw.2 (by rintro _ ⟨c,rfl⟩; exact hl c),?_,?_⟩
  · apply (b y).2.2
    intro c hc
    exact (hf ⟨c,hc⟩).trans (f.mono (lw.1 ⟨⟨c,hc⟩,rfl⟩))
  intro t tx yt
  apply lw.2
  rintro _ ⟨c,rfl⟩
  exact mn c _ tx (c.property.2.trans yt)

omit [Cpo X] in
theorem dcc_of_finitary (h : Finitary X) : CompactDCC X := by
  intro S k ne
  obtain ⟨x,hx⟩ := ne
  have f : (S ∩ Iic x).Finite := (h x (k x hx)).subset Set.inter_subset_right
  obtain ⟨v,⟨hv,vx⟩,mn⟩ := f.exists_minimal ⟨x,hx,le_rfl⟩
  exact ⟨v,hv,fun _ t e => mn ⟨t,e.trans vx⟩ e⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Universal -/
noncomputable section
/-!
Full subcategories are specified solely by a predicate on pointed meet
cpos. The two choices of arrows are the full hom sets for their respective
notions of stability. The chosen objects for products and exponentials
are arbitrary, with only the ordinary universal properties as hypotheses.
-/
universe u
namespace StableBifiniteness

structure Obj where
  carrier : Type u
  [order : PartialOrder carrier]
  [dcpo : Cpo carrier]

attribute [instance] Obj.order Obj.dcpo
instance : CoeSort Obj.{u} (Type u) := ⟨Obj.carrier⟩

def bundle (X : Type u) [PartialOrder X] [Cpo X] : Obj.{u} where
  carrier := X
  order := inferInstance
  dcpo := inferInstance

abbrev ClassOf := Obj.{u} → Prop

variable {m : Convention} {C : ClassOf.{u}} {A B X : Obj.{u}}

structure ProductOf (m : Convention) (C : ClassOf.{u}) (A B : Obj.{u}) where
  obj : Obj.{u}
  mem : C obj
  fst : obj ⇒ₛ A
  snd : obj ⇒ₛ B
  left : Allowed m fst
  right : Allowed m snd
  pair : ∀ {Z : Obj.{u}}, C Z → ∀ (f : Z ⇒ₛ A) (g : Z ⇒ₛ B), Allowed m f → Allowed m g →
    ∃! h : Z ⇒ₛ obj, Allowed m h ∧ ∀ z, fst (h z) = f z ∧ snd (h z) = g z

structure Products (m : Convention) (C : ClassOf.{u}) where
  prod : ∀ {A B}, C A → C B → ProductOf m C A B

/-- Uncurried equality spelled out on points of the chosen products. -/
def Transposes {E Z : Obj.{u}} (P : ProductOf m C E A) (Q : ProductOf m C Z A)
    (ev : P.obj ⇒ₛ B) (f : Q.obj ⇒ₛ B) (g : Z ⇒ₛ E) :=
  ∀ v w, P.fst w = g (Q.fst v) → P.snd w = Q.snd v → ev w = f v

structure ExponentialOf (P : Products m C) (ca : C A) (cb : C B) where
  obj : Obj.{u}
  mem : C obj
  ev : (P.prod mem ca).obj ⇒ₛ B
  allowed : Allowed m ev
  universal : ∀ {Z} (cz : C Z) (f : (P.prod cz ca).obj ⇒ₛ B), Allowed m f →
    ∃! g : Z ⇒ₛ obj, Allowed m g ∧ Transposes (P.prod mem ca) (P.prod cz ca) ev f g

structure CCCData (m : Convention) (C : ClassOf.{u}) where
  terminal : ∃ T, C T ∧ ∀ {Z}, C Z → ∃! f : Z ⇒ₛ T, Allowed m f
  products : Products m C
  exponentials : ∀ {A B} (ca : C A) (cb : C B), ExponentialOf products ca cb

def FullCCC (m : Convention) (C : ClassOf.{u}) : Prop :=
  (∀ X, C X → Omega X) ∧ Nonempty (CCCData m C)

theorem compact_or_equal {D : Type u} [PartialOrder D] [Cpo D] (a : Algebraic D) (x y : D) :
    (∃ d : D, Compact d ∧ ¬ d ≤ Cpo.zero) ∨ x = y := by
  by_cases h : ∃ d : D, Compact d ∧ ¬ d ≤ Cpo.zero
  · exact Or.inl h
  have u : ∀ t : D, t ≤ Cpo.zero := by
    intro t
    apply (a t).2.2
    intro b hb
    exact Classical.byContradiction fun n => h ⟨b,hb.1,n⟩
  exact Or.inr (le_antisymm ((u x).trans (Cpo.bot _)) ((u y).trans (Cpo.bot _)))

namespace ProductOf
variable (P : ProductOf m C A B)

def coords (v : P.obj) := (P.fst v,P.snd v)

theorem onto : Function.Surjective P.coords := by
  rintro ⟨x,y⟩
  obtain ⟨h,⟨_,e⟩,_⟩ := P.pair P.mem (Hom.const P.obj x) (Hom.const P.obj y)
    (allowed_const x) (allowed_const y)
  exact ⟨h Cpo.zero,Prod.ext (e _).1 (e _).2⟩

theorem inj {v w : P.obj} (a : P.fst v = P.fst w) (b : P.snd v = P.snd w) : v = w := by
  have e := P.pair P.mem (Hom.const P.obj (P.fst w)) (Hom.const P.obj (P.snd w))
    (allowed_const _) (allowed_const _)
  have eq := e.unique (y₁ := Hom.const P.obj v) (y₂ := Hom.const P.obj w)
    ⟨allowed_const _,fun _ => ⟨a,b⟩⟩ ⟨allowed_const _,fun _ => ⟨rfl,rfl⟩⟩
  exact congrArg (fun f : End P.obj => f Cpo.zero) eq

theorem comparison (a : Algebraic P.obj) (x y : P.obj) :
    P.coords x ≤ P.coords y ↔ x ≤ y := by
  refine ⟨?_,fun e => ⟨P.fst.mono e,P.snd.mono e⟩⟩
  intro e
  rcases compact_or_equal a x y with ⟨d,k,n⟩|eq
  · have l : P.fst x ≤ P.fst y := e.1
    have r : P.snd x ≤ P.snd y := e.2
    obtain ⟨f,⟨_,g⟩,_⟩ := P.pair P.mem (threshold k l) (threshold k r)
      (allowed_threshold _ _) (allowed_threshold _ _)
    have lo : f Cpo.zero = x := P.inj ((g _).1.trans (low _ _ n)) ((g _).2.trans (low _ _ n))
    have hi : f d = y := P.inj ((g _).1.trans (high _ _ le_rfl)) ((g _).2.trans (high _ _ le_rfl))
    exact lo.ge.trans ((f.mono (Cpo.bot _)).trans hi.le)
  exact eq.le

def iso (a : Algebraic P.obj) : P.obj ≃o A × B :=
  orderIso P.coords P.onto (P.comparison a)

theorem iso_eval (a : Algebraic P.obj) (x : P.obj) :
    P.iso a x = (P.fst x,P.snd x) := rfl

end ProductOf
end StableBifiniteness

end

/-! ## StableBifiniteness.Internal -/
noncomputable section
/-! Recovering evaluation on the ordinary product. No closure of the
object predicate under isomorphisms is used. -/
universe u
namespace StableBifiniteness
variable {m : Convention} {C : ClassOf.{u}} {A B : Obj.{u}}

structure Exponential (m : Convention) (C : ClassOf.{u}) (A B : Obj.{u}) where
  obj : Obj.{u}
  mem : C obj
  ev : obj × A ⇒ₛ B
  valid : Allowed m ev
  transpose : ∀ {Z : Obj.{u}}, C Z → ∀ f : Z × A ⇒ₛ B, Allowed m f →
    ∃! g : Z ⇒ₛ obj, Allowed m g ∧ ∀ z x, ev (g z,x) = f (z,x)

def ExponentialOf.normalize {P : Products m C} {ca : C A} {cb : C B}
    (E : ExponentialOf P ca cb) (om : ∀ X, C X → Omega X) :
    Exponential m C A B := by
  let p := P.prod E.mem ca
  let ep := p.iso (om _ p.mem).1
  let ev := E.ev.comp (isoHom ep.symm)
  have red : ∀ v, ev (p.coords v) = E.ev v := fun v => congrArg E.ev.val (ep.symm_apply_apply v)
  refine ⟨E.obj,E.mem,ev,E.allowed.comp (allowed_iso _),?_⟩
  intro Z cz f af
  let q := P.prod cz ca
  let eq := q.iso (om _ q.mem).1
  let t := f.comp (isoHom eq)
  obtain ⟨g,⟨ag,rel⟩,uniq⟩ := E.universal cz t (af.comp (allowed_iso _))
  refine ⟨g,⟨ag,?_⟩,?_⟩
  · intro z x
    obtain ⟨v,hv⟩ := q.onto (z,x)
    obtain ⟨w,hw⟩ := p.onto (g z,x)
    have l : p.fst w = g (q.fst v) := (congrArg Prod.fst hw).trans
      (congrArg g (congrArg Prod.fst hv).symm)
    have r : p.snd w = q.snd v := (congrArg Prod.snd hw).trans (congrArg Prod.snd hv).symm
    exact (congrArg ev.val hw).symm.trans ((red w).trans
      ((rel v w l r).trans (congrArg f.val hv)))
  rintro h ⟨ah,hh⟩
  refine uniq h ⟨ah,?_⟩
  intro v w l r
  have a : p.coords w = (h (q.fst v),q.snd v) := Prod.ext l r
  exact (red w).symm.trans ((congrArg ev.val a).trans (hh _ _))

structure Internal (m : Convention) (C : ClassOf.{u}) : Prop where
  alg : ∀ X, C X → Omega X
  diag : ∀ X, C X → Allowed m ((Hom.ident X).pair (Hom.ident X))
  exp : ∀ A B, C A → C B → Nonempty (Exponential m C A B)

theorem FullCCC.internal (h : FullCCC m C) : Internal m C := by
  obtain ⟨om,⟨s⟩⟩ := h
  refine ⟨om,?_,fun _ _ a b => ⟨(s.exponentials a b).normalize om⟩⟩
  intro X cx
  let q := s.products.prod cx cx
  let e := q.iso (om _ q.mem).1
  obtain ⟨g,⟨a,r⟩,_⟩ := q.pair cx (Hom.ident X) (Hom.ident X) allowed_id allowed_id
  have eq : (isoHom e).comp g = (Hom.ident X).pair (Hom.ident X) :=
    Hom.ext fun z => Prod.ext (r z).1 (r z).2
  rw [← eq]
  exact (allowed_iso _).comp a

namespace Exponential
variable (E : Exponential m C A B)

def read : E.obj ⇒ₛ A ⇒ₛ B := Hom.curry E.ev

theorem point (ca : C A) (f : A ⇒ₛ B) (ok : Allowed m f) :
    ∃ v, E.read v = f := by
  obtain ⟨g,⟨_,rel⟩,_⟩ := E.transpose ca (f.comp Hom.snd) (ok.comp allowed_snd)
  exact ⟨g Cpo.zero,Hom.ext fun x => rel Cpo.zero x⟩

theorem ext (ca : C A) {v w : E.obj} (e : E.read v = E.read w) : v = w := by
  let fq : A ⇒ₛ E.obj × A := (Hom.const A w).pair (Hom.ident A)
  have ok : Allowed m fq := by
    intro _ x y h
    exact ⟨y.2,h.2,⟨h.1,le_rfl⟩,fun _ _ a => a.2⟩
  let f := (E.ev.comp fq).comp (Hom.snd : A × A ⇒ₛ A)
  have t := E.transpose ca f ((E.valid.comp ok).comp allowed_snd)
  have eq := t.unique (y₁ := Hom.const A v) (y₂ := Hom.const A w)
    ⟨allowed_const _,fun _ x => congrArg (fun u : A ⇒ₛ B => u x) e⟩
    ⟨allowed_const _,fun _ _ => rfl⟩
  exact congrArg (fun h : A ⇒ₛ E.obj => h Cpo.zero) eq

theorem finite_read (ca : C A) (om : Omega E.obj) {d : A}
    (f : A ⇒ₛ B) (ok : Allowed m f) (h : Compact (f d)) :
    ∃ v : E.obj, Compact v ∧ ∀ a ≤ d, E.read v a = f a := by
  obtain ⟨z,hz⟩ := E.point ca f ok
  obtain ⟨v,hv,vz,vf⟩ := fcompact_witness ((Hom.applyAt d).comp E.read) om.1
    h (x := z) (show f d ≤ E.read z d by rw [hz])
  have l := (E.read.mono vz).trans hz.le
  exact ⟨v,hv,fun _ e => Hom.agree l le_rfl e (le_antisymm (l.1 _) vf)⟩

end Exponential
end StableBifiniteness

end

/-! ## StableBifiniteness.Decreasing -/
noncomputable section
/-! A decreasing compact chain is impossible even when only the
least-input stable functions are available in an exponential. -/
universe u
namespace StableBifiniteness
open Set
variable {X : Type u} [PartialOrder X] [Cpo X]

theorem glb_chain (diag : LeastInputs ((Hom.ident X).pair (Hom.ident X)).val)
    {d : ℕ → X} (l : StrictAnti d) :
    ∃ b, (∀ n, b ≤ d n) ∧ ∀ t, (∀ n, t ≤ d n) → t ≤ b := by
  let S := {t | ∀ n, t ≤ d n}
  have dir : Asc S := by
    refine ⟨⟨Cpo.zero,fun _ => Cpo.bot _⟩,?_⟩
    intro x y hx hy
    obtain ⟨z,_,p,least⟩ := diag (d 0) (x,y) ⟨hx 0,hy 0⟩
    exact ⟨z,fun n => least _ (l.antitone (Nat.zero_le n)) ⟨hx n,hy n⟩,p.1,p.2⟩
  obtain ⟨b,hb⟩ := Cpo.complete dir
  exact ⟨b,fun n => hb.2 (fun _ h => h n),fun _ h => hb.1 h⟩

theorem chain_code_minimum
    (diag : LeastInputs ((Hom.ident X).pair (Hom.ident X)).val)
    {d : ℕ → X} (k : ∀ n, Compact (d n)) (l : StrictAnti d) (S : Set ℕ) :
    ∃ f : End X, LeastInputs f.val ∧ ∀ n, f (d n) = d n ↔ n ∈ S := by
  classical
  obtain ⟨b,lo,glb⟩ := glb_chain diag l
  have pick : ∀ x : X, ∃ v, (v = b ∨ ∃ n ∈ S, d n ≤ x ∧ v = d n) ∧
      b ≤ v ∧ ∀ n ∈ S, d n ≤ x → d n ≤ v := by
    intro x
    by_cases e : ∃ n ∈ S, d n ≤ x
    · obtain ⟨a,c⟩ := Nat.find_spec e
      exact ⟨d (Nat.find e),Or.inr ⟨_,a,c,rfl⟩,lo _,
        fun n hn h => l.antitone (Nat.find_min' e ⟨hn,h⟩)⟩
    exact ⟨b,Or.inl rfl,le_rfl,fun n hn h => (e ⟨n,hn,h⟩).elim⟩
  choose f vf lb reach using pick
  have mono : Monotone f := by
    intro x y xy
    rcases vf x with e|⟨n,hn,nx,e⟩
    · exact e.le.trans (lb y)
    exact e.le.trans (reach y n hn (nx.trans xy))
  have cont : ∀ ⦃s : Set X⦄ ⦃x t⦄, Asc s → IsLUB s x → (∀ a ∈ s, f a ≤ t) → f x ≤ t := by
    intro s x t hs hx h
    rcases vf x with e|⟨n,hn,nx,e⟩
    · obtain ⟨a,ha⟩ := hs.ne
      exact e.le.trans ((lb a).trans (h _ ha))
    obtain ⟨a,ha,da⟩ := k n hs hx nx
    exact e.le.trans ((reach a n hn da).trans (h a ha))
  have least : LeastInputs f := by
    intro x y hx
    by_cases yb : y ≤ b
    · exact ⟨Cpo.zero,Cpo.bot _,yb.trans (lb _),fun _ _ _ => Cpo.bot _⟩
    let T := {n | n ∈ S ∧ y ≤ d n}
    have up : ∃ n, ¬ y ≤ d n := Classical.not_forall.mp (fun h => yb (glb y h))
    obtain ⟨n,hn⟩ := up
    have ft : T.Finite := (Set.finite_Iic n).subset (by
      intro i hi
      by_contra nle
      exact hn (hi.2.trans (l.antitone (le_of_not_ge nle))))
    have some : ∀ t, y ≤ f t → ∃ i ∈ T, d i ≤ t := by
      intro t yt
      rcases vf t with e|⟨i,hi,it,e⟩
      · exact (yb (yt.trans e.le)).elim
      exact ⟨i,⟨hi,yt.trans e.le⟩,it⟩
    obtain ⟨i,hi,_⟩ := some x hx
    obtain ⟨m,hm⟩ := ft.exists_maximal ⟨i,hi⟩
    have min : ∀ t, y ≤ f t → d m ≤ t := by
      intro t yt
      obtain ⟨j,hj,jt⟩ := some t yt
      have jm : j ≤ m := (le_total j m).elim id (hm.le_of_ge hj)
      exact (l.antitone jm).trans jt
    exact ⟨d m,min x hx,hm.prop.2.trans (reach _ m hm.prop.1 le_rfl),fun t _ => min t⟩
  let F : End X := ⟨f,mono,cont,fun _ _ _ _ a h u v => least.stable mono a h u v⟩
  refine ⟨F,least,?_⟩
  intro n
  change f (d n) = d n ↔ n ∈ S
  rcases vf (d n) with e|⟨i,hi,h,e⟩
  · have nd : d n ≠ b := fun q => (l (Nat.lt_succ_self n)).not_ge (q.le.trans (lo _))
    exact ⟨fun q => (nd (q.symm.trans e)).elim,fun a =>
      le_antisymm (e.le.trans (lo _)) (reach _ _ a le_rfl)⟩
  exact ⟨fun q => l.injective (e.symm.trans q) ▸ hi,
    fun a => le_antisymm (e.le.trans h) (reach _ _ a le_rfl)⟩

variable {C : ClassOf.{u}} {A : Obj.{u}}

theorem Internal.dcc (h : Internal .minimum C) (ca : C A) : CompactDCC A := by
  intro S ks ne
  apply min_from_sequences _ ne
  intro d hd lt
  have k : ∀ n, Compact (d n) := fun n => ks _ (hd n)
  obtain ⟨E⟩ := h.exp _ _ ca ca
  let decode := fun v : E.obj => {n : ℕ | E.read v (d (n+1)) = d (n+1)}
  apply no_all_codes (h.alg _ E.mem).2 decode
  intro T
  let R := insert 0 (Nat.succ '' T)
  obtain ⟨f,hf,fix⟩ := chain_code_minimum (h.diag A ca rfl) k lt R
  have eq : f (d 0) = d 0 := (fix 0).mpr (Set.mem_insert ..)
  obtain ⟨v,kv,r⟩ := E.finite_read ca (h.alg _ E.mem) (d := d 0) f (fun _ => hf)
    (by rw [eq]; exact k _)
  refine ⟨v,kv,Set.ext ?_⟩
  intro n
  change E.read v (d (n+1)) = d (n+1) ↔ n ∈ T
  rw [r _ (lt.antitone (Nat.zero_le _)),fix]
  refine ⟨?_,fun e => Or.inr ⟨n,e,rfl⟩⟩
  rintro (e|⟨j,hj,eq⟩)
  · exact (Nat.succ_ne_zero n e).elim
  exact Nat.succ.inj eq ▸ hj

theorem Internal.all (h : Internal .minimum C) {A B : Obj.{u}} (a : C A) (b : C B)
    (f : A ⇒ₛ B) : LeastInputs f.val :=
  least_of_dcc (h.alg _ a).1 (h.alg _ b).1 (h.dcc a) f

end StableBifiniteness

end
