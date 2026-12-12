module

public import Solution.Foundation

@[expose] public section

/-!
The Amadio–Curien problem and the third stable endomorphism space

Main results in namespace StableBifiniteness.
* Third-iterate criterion — `third_iff`
* Largest subcategory — `amadio_curien`, `amadio_curien_mathlib`
* Counterexample for one iteration — `OneStep.one_step`
* Compact elements of the iterated endomorphism spaces — `OneStep.compact_classification`, `OneStep.second_codes`

Solution.Foundation develops the order theory, stable maps and finite tests.
This module proves the three-iterate criterion, its categorical consequence
and the one-step counterexample.
-/
set_option autoImplicit false

/-! ## StableBifiniteness.Inheritance -/
noncomputable section
/-! A stable map below a constant is constant. The full lower
approximation of each point of the argument type is visible below
the corresponding constant, with compactness in both directions. -/
universe u v
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]

theorem under_constant {f : X ⇒ₛ Y} {y : Y} (h : f ≤ Hom.const X y) :
    f = Hom.const X (f Cpo.zero) := by
  apply Hom.ext
  intro x
  exact le_antisymm (h.2 (Cpo.bot x) le_rfl (h.1 x)) (f.mono (Cpo.bot _))

theorem omega_range (h : Omega (X ⇒ₛ Y)) : Omega Y := by
  let ev : (X ⇒ₛ Y) ⇒ₛ Y := Hom.applyAt Cpo.zero
  let emb : Y ⇒ₛ X ⇒ₛ Y := Hom.constants X
  constructor
  · intro y
    have eq : Appr y = ev '' Appr (emb y) := by
      apply Set.ext
      intro a
      constructor
      · rintro ⟨k,l⟩
        exact ⟨emb a,⟨compact_const X k,emb.mono l⟩,rfl⟩
      rintro ⟨f,⟨k,l⟩,rfl⟩
      refine ⟨?_,l.1 Cpo.zero⟩
      have fe : f = emb (ev f) := under_constant l
      intro S v d u r
      obtain ⟨_,⟨w,hw,rfl⟩,e⟩ := k (d.image emb.mono) (emb.lub d u)
        (fe.le.trans (emb.mono r))
      exact ⟨w,hw,e.1 Cpo.zero⟩
    rw [eq]
    obtain ⟨d,l⟩ := h.1 (emb y)
    exact ⟨d.image ev.mono,ev.lub d l⟩
  apply (h.2.image ev).mono
  intro y ky
  exact ⟨emb y,compact_const X ky,rfl⟩

theorem omega_down (h : Omega (End X)) : Omega X := omega_range h

end StableBifiniteness

end

/-! ## Further.Ambient -/
noncomputable section
/-!
Stable retracts of a meet-cpo whose endospace is countably algebraic.
A compact may retract to a noncompact in general. The key is to restrict it
first to the image of the retracted point while staying in its principal ideal.
-/
universe u v
namespace StableBifiniteness.Retract
open Set

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
    (p : Retract X Y) {x y z : X} {a b : Y}

theorem lift_compact (h : Algebraic Y) (k : Compact x) :
    ∃ a ∈ Appr (p.i x), p.r a = x := by
  obtain ⟨d,l⟩ := h (p.i x)
  obtain ⟨_,⟨a,ha,rfl⟩,xa⟩ := k (d.image p.r.mono) (p.r.lub d l) (p.ri x).ge
  exact ⟨a,ha,le_antisymm ((p.r.mono ha.2).trans (p.ri _).le) xa⟩

theorem down_compact (k : Compact a) (e : a ≤ p.i (p.r a)) : Compact (p.r a) := by
  intro S w d l h
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := k (d.image p.i.mono) (p.i.lub d l) (e.trans (p.i.mono h))
  exact ⟨x,hx,(p.r.mono e).trans (p.ri _).le⟩

theorem chart (h : Algebraic Y) (om : Omega (End Y)) (k : a ∈ Appr (p.i x)) (l : y ≤ p.r a) :
    a ⊓ₛ p.i y ∈ Appr (p.i y) ∧ p.r (a ⊓ₛ p.i y) = y ∧ Compact y := by
  have yx := l.trans ((p.r.mono k.2).trans (p.ri _).le)
  have iy := p.i.mono yx
  have b := Cpo.m.r k.2 iy
  have c := compact_below h om k.1 (Cpo.m.l k.2 iy)
  have e : p.r (a ⊓ₛ p.i y) = y := by
    rw [p.r.cap k.2 iy,p.ri,Cpo.m.cap_right l]
  refine ⟨⟨c,b⟩,e,?_⟩
  rw [← e]
  exact p.down_compact c (by rw [e]; exact b)

include p

theorem regular (h : Algebraic Y) (om : Omega (End Y)) (k : Compact x) (l : y ≤ x) :
    Compact y := by
  obtain ⟨a,ha,e⟩ := p.lift_compact h k
  exact (p.chart h om ha (l.trans e.ge)).2.2

theorem algebraic (h : Algebraic Y) (om : Omega (End Y)) : Algebraic X := by
  intro x
  have eq : Appr x = p.r '' Appr (p.i x) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨c,l⟩
      obtain ⟨a,ha,e⟩ := p.lift_compact h c
      exact ⟨a,⟨ha.1,ha.2.trans (p.i.mono l)⟩,e⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨(p.chart h om ha le_rfl).2.2,(p.r.mono ha.2).trans (p.ri _).le⟩
  rw [eq]
  obtain ⟨d,l⟩ := h (p.i x)
  exact ⟨d.image p.r.mono,by simpa only [p.ri] using p.r.lub d l⟩

theorem omega (om : Omega Y) (oe : Omega (End Y)) : Omega X := by
  refine ⟨p.algebraic om.1 oe,(om.2.image p.r).mono ?_⟩
  intro x k
  obtain ⟨a,ha,e⟩ := p.lift_compact om.1 k
  exact ⟨a,ha.1,e⟩

theorem below_mub (ex : p.r a = x)
    (ey : p.r b = y) (xy : Mub x y z)
    (m : ∃ t, Mub a b t ∧ t ≤ p.i z) :
    ∃ t, Mub a b t ∧ p.r t = z := by
  obtain ⟨t,mt,tz⟩ := m
  have l := (p.r.mono tz).trans (p.ri _).le
  exact ⟨t,mt,le_antisymm l (xy.least (ex.ge.trans (p.r.mono mt.left))
    (ey.ge.trans (p.r.mono mt.right)) l)⟩

theorem finite_choices (alg : Algebraic Y) (m : PropertyM Y) (kx : Compact x) (ky : Compact y) :
    {z | Mub x y z}.Finite := by
  obtain ⟨a,ha,ex⟩ := p.lift_compact alg kx
  obtain ⟨b,hb,ey⟩ := p.lift_compact alg ky
  obtain ⟨fin,ub⟩ := m ha.1 hb.1
  apply (fin.image p.r).subset
  intro z hz
  exact p.below_mub ex ey hz (ub _ (ha.2.trans (p.i.mono hz.left))
    (hb.2.trans (p.i.mono hz.right)))

theorem extrema (alg : Algebraic Y) (oe : Omega (End Y)) (kx : Compact x)
    {S : Set X} (sx : S ⊆ Iic x) (ne : S.Nonempty) :
    (∃ m, Minimal (· ∈ S) m) ∧ (∃ m, Maximal (· ∈ S) m) := by
  obtain ⟨a,ha,e⟩ := p.lift_compact alg kx
  let f (t : X) := a ⊓ₛ p.i t
  have spec : ∀ t ∈ S, p.r (f t) = t ∧ Compact (f t) ∧ f t ≤ a := by
    intro t ht
    have tx : t ≤ x := sx ht
    have l := p.chart alg oe ha (tx.trans e.ge)
    exact ⟨l.2.1,l.1.1,Cpo.m.l ha.2 (p.i.mono tx)⟩
  have mono : ∀ u v, v ∈ S → u ≤ v → f u ≤ f v :=
    fun _ _ h l => Cpo.m.mono ha.2 (p.i.mono (sx h)) le_rfl (p.i.mono l)
  have caps : ∀ t ∈ f '' S, Compact t ∧ t ≤ a := by
    rintro _ ⟨t,ht,rfl⟩
    exact (spec t ht).2
  obtain ⟨_,⟨l,hl,rfl⟩,mn⟩ := compact_min oe (S := f '' S)
    (fun _ a => (caps _ a).1) (ne.image f)
  obtain ⟨_,⟨r,hr,rfl⟩,mx⟩ := compact_max oe ha.1 caps (ne.image f)
  refine ⟨⟨l,hl,?_⟩,⟨r,hr,?_⟩⟩
  · intro t ht tl
    have m := p.r.mono (mn (mem_image_of_mem f ht) (mono t l hl tl))
    rwa [(spec _ hl).1,(spec _ ht).1] at m
  intro t ht rt
  have m := p.r.mono (mx (mem_image_of_mem f ht) (mono r t ht rt))
  rwa [(spec _ ht).1,(spec _ hr).1] at m

end StableBifiniteness.Retract

end

/-! ## StableBifiniteness.Tagging -/
noncomputable section
/-!
Intervals of endomorphisms distinguish subidentities on all points
forced by a finite collection of compact seeds. We only need countably
many compacts in the ambient algebraic type, with no restriction on the
size of their principal ideals.
-/
universe u v w
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} {W : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder W] [Cpo X] [Cpo Y] [Cpo W]

def Hom.exchange : (X ⇒ₛ Y ⇒ₛ W) ⇒ₛ Y ⇒ₛ X ⇒ₛ W :=
  Hom.currying.comp ((Hom.pre (Hom.snd.pair Hom.fst)).comp Hom.uncurrying)

def exchangeRetract : Retract (X ⇒ₛ Y ⇒ₛ W) (Y ⇒ₛ X ⇒ₛ W) :=
  ⟨Hom.exchange,Hom.exchange,fun _ => Hom.ext fun _ => Hom.ext fun _ => rfl⟩

def boxArrow (r : Retract X W) (s : Retract (Box X) W) : Retract (Box (End X)) (End W) :=
  exchangeRetract.trans (r.arrow s)

/-- One compact element remembers the restriction of Q to every
point fixed by all projections fixing the finite seed. -/
theorem remember (r : Retract (Box (End X)) W) (alg : Algebraic W)
    {S : Set X} (fin : S.Finite) (ks : ∀ a ∈ S, Compact a)
    {Q : End X} (sub : Q ≤ Hom.ident X) :
    ∃ c : W, Compact c ∧
      ∀ x : X, (∀ P : End X, P ≤ Hom.ident X → (∀ a ∈ S, P a = a) → P x = x) →
        r.r c false x = Q x := by
  let b := box sub
  let A := Appr (r.i b)
  have d : Asc A := (alg _).1
  have h : IsLUB A (r.i b) := (alg _).2
  have lift : ∀ a ∈ S, ∃ c ∈ A, a ≤ r.r c true a := by
    intro a ha
    let ev : W ⇒ₛ X := (Hom.applyAt a).comp ((Hom.applyAt true).comp r.r)
    have ea : ev (r.i b) = a := by
      change r.r (r.i b) true a = a
      rw [r.ri]
      exact congrArg (fun f : End X => f a) (box_hi sub)
    obtain ⟨_,⟨c,hc,rfl⟩,e⟩ := ks a ha (d.image ev.mono) (ev.lub d h) ea.ge
    exact ⟨c,hc,e⟩
  obtain ⟨c,hc,fix⟩ := d.choose_finite fin (fun a c => a ≤ r.r c true a) lift
    (fun a _ _ _ _ _ l e => e.trans (((r.r.mono l).1 true).1 a))
  have le : r.r c ≤ b := (r.r.mono hc.2).trans (r.ri b).le
  have top : r.r c true ≤ Hom.ident X := (le.1 _).trans (box_hi sub).le
  have seed : ∀ a ∈ S, r.r c true a = a :=
    fun a ha => le_antisymm (top.1 a) (fix a ha)
  refine ⟨c,hc.1,?_⟩
  intro x forced
  have low : r.r c false = r.r c true ⊓ₛ Q := by
    rw [(box_le.mp le).2]
    exact congrArg (Cpo.m.cap (r.r c true)) (box_lo sub)
  rw [low,Hom.meet_app top sub,forced _ top seed,Cpo.m.cap_right (show Q x ≤ x from sub.1 x)]

end StableBifiniteness

end

/-! ## Further.BoxCriterion -/
noncomputable section
/-!
The interval object can replace the full endomorphism space in the
minimal-upper-bound obstruction. This avoids a whole ambient iteration
when two successive Boolean arguments can be coded together.
-/
universe u v w
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} {W : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder W] [Cpo X] [Cpo Y] [Cpo W]

theorem box_choice {u v a b d : X} (bu : b ≤ u) (bv : b ≤ v)
    (m : Mub u v d) (ad : a ≤ d) (ua : u ⊓ₛ a = b) (va : v ⊓ₛ a = b) :
    Mub (box bu) (box bv) (box ad) := by
  apply box_mub_of
  · rw [box_le,box_hi,box_hi,box_lo,box_lo,ua]
    exact ⟨m.left,rfl⟩
  · rw [box_le,box_hi,box_hi,box_lo,box_lo,va]
    exact ⟨m.right,rfl⟩
  rwa [box_hi,box_hi,box_hi]

theorem finitary_from_box (p : Retract X Y) (alg : Algebraic Y)
    (oe : Omega (End Y))
    (many : ∀ ⦃f g : Box X⦄, Compact f → Compact g → {z | Mub f g z}.Finite) :
    Finitary X := by
  intro k ck
  by_contra ni
  let S := {x : X | x ≤ k ∧ (Iic x).Infinite}
  obtain ⟨d,⟨dk,inf⟩,mn⟩ := (p.extrema alg oe ck (S := S)
    (fun _ g => g.1) ⟨k,le_rfl,ni⟩).1
  have cd := p.regular alg oe ck dk
  have lo : ∀ x, x < d → (Iic x).Finite := by
    intro x xd
    by_contra h
    exact xd.not_ge (mn ⟨xd.le.trans dk,h⟩ xd.le)
  let T := {b : X | b ≤ d ∧ (Icc b d).Infinite}
  have t0 : Cpo.zero ∈ T := ⟨Cpo.bot _,inf.mono (fun _ x => ⟨Cpo.bot _,x⟩)⟩
  obtain ⟨b,⟨bd,bi⟩,mx⟩ := (p.extrema alg oe cd (S := T) (fun _ h => h.1) ⟨_,t0⟩).2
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
  have lu : Compact (box bu) := compact_of_top (by rw [box_hi];exact p.regular alg oe cd ud)
  have lv : Compact (box bv.le) := compact_of_top (by rw [box_hi];exact p.regular alg oe cd vd.le)
  apply common
  apply ((many lu lv).image (fun f : Box X => f false)).subset
  intro a ha
  have ad := ha.1.2.1
  exact ⟨box ad.le,box_choice bu bv.le m ad.le ha.1.2.2.2 ha.2.2.2.2,box_lo ad.le⟩

theorem boxed_finitary (r : Retract (Box X) Y) (alg : Algebraic Y)
    (oe : Omega (End Y)) : Finitary X :=
  finitary_from_box ((Retract.constant Bool).trans r) alg oe (fun _ _ =>
    r.finite_choices alg (propertyM alg oe))

theorem regular_box (r : Retract (Box X) Y) (a : Omega Y)
    (e : Omega (End Y)) : Good X := by
  let p : Retract X Y := (Retract.constant Bool).trans r
  have b := p.algebraic a.1 e
  have f := boxed_finitary r a.1 e
  refine ⟨b,?_,f⟩
  intro x y k l
  refine ⟨p.finite_choices a.1 (propertyM a.1 e) k l,?_⟩
  intro z xz yz
  obtain ⟨i,hi,xi⟩ := k (b z).1 (b z).2 xz
  obtain ⟨j,hj,yj⟩ := l (b z).1 (b z).2 yz
  obtain ⟨t,ht,it,jt⟩ := (b z).1.up hi hj
  let U := {u : X | u ≤ t ∧ x ≤ u ∧ y ≤ u}
  obtain ⟨w,⟨wt,xw,yw⟩,mn⟩ := (p.extrema a.1 e ht.1 (S := U) (fun _ h => h.1)
    ⟨t,le_rfl,xi.trans it,yj.trans jt⟩).1
  exact ⟨w,⟨xw,yw,fun _ h g v => mn ⟨v.trans wt,h,g⟩ v⟩,wt.trans ht.2⟩

theorem fewer_types (good : Good X)
    (r : Retract (Box (End (Box X))) Y) (a : Omega Y) (e : Omega (End Y)) :
    FewColors good.basis := by
  have h := regular_box r a e
  apply few_of_box good
  exact approxAt_retract (Retract.refl _) h.alg h.fin

end StableBifiniteness

end

/-! ## Further.ThirdGate -/
noncomputable section
/-!
The third endospace suffices to produce a single-type binary implication.
Two independent compact thresholds let the second endospace store an
interval of endomaps of the interval space.
-/
universe u
namespace StableBifiniteness
open Set

variable {X : Type u} [PartialOrder X] [Cpo X]
    {x y w : X} {B : Set X}

def square_retract (a : Compact x) (b : Compact y) (xw : x ≤ w) (yw : y ≤ w)
    (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) : Retract (Bool × Bool) X where
  i := square xw yw
  r := (testBit a).pair (testBit b)
  ri := by
    rintro ⟨_|_,_|_⟩
    · exact Prod.ext (bitOff a (fun h => xy (h.trans (Cpo.m.r xw yw))))
        (bitOff b (fun h => yx (h.trans (Cpo.m.l xw yw))))
    · exact Prod.ext (bitOff a xy) (bitOn b le_rfl)
    · exact Prod.ext (bitOn a le_rfl) (bitOff b yx)
    · exact Prod.ext (bitOn a xw) (bitOn b yw)

theorem has_square (g : Good X) (s : ∀ a ∈ B, Compact a) (gen : Generated Cpo.zero B)
    (inf : B.Infinite) : Nonempty (Retract (Bool × Bool) X) := by
  by_contra no
  obtain ⟨S,f,sb,min⟩ := gen
  let A := insert Cpo.zero S
  let T := ⋃ t ∈ A, Iic t
  have comp : ∀ t ∈ A, Compact t := by
    rintro _ (rfl|h)
    · exact compact_zero
    exact s _ (sb h)
  have small : T.Finite := (f.insert _).biUnion (fun t h => g.fin t (comp t h))
  have cl : Closed Cpo.zero T := by
    refine ⟨mem_iUnion₂.mpr ⟨_,Set.mem_insert _ _,le_rfl⟩,fun _ _ => Cpo.bot _,?_,?_⟩
    · intro a b h _ ab
      obtain ⟨t,mt,bt⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨t,mt,le_trans ab bt⟩
    intro a b w ha hb m
    by_cases ab : a ≤ b
    · exact (le_antisymm m.right (m.least ab le_rfl m.right)) ▸ hb
    by_cases ba : b ≤ a
    · exact (le_antisymm m.left (m.least le_rfl ba m.left)) ▸ ha
    obtain ⟨t,ht,at'⟩ := mem_iUnion₂.mp ha
    obtain ⟨u,hu,bu⟩ := mem_iUnion₂.mp hb
    exact (no ⟨square_retract (g.fin.below g.alg (comp t ht) at')
      (g.fin.below g.alg (comp u hu) bu) m.left m.right ab ba⟩).elim
  exact inf (small.subset (min T cl (fun t h => mem_iUnion₂.mpr ⟨t,Or.inr h,le_rfl⟩)))

def box2 (sq : Retract (Bool × Bool) X) : Retract (Box (Box X)) (End X) :=
  curryRetract.trans (sq.arrow (Retract.refl X))

def bit_of_square (sq : Retract (Bool × Bool) X) : Retract Bool X :=
  (show Retract Bool (Bool × Bool) from
    ⟨(Hom.ident Bool).pair (Hom.const Bool false),Hom.fst,fun _ => rfl⟩).trans sq

def type_budget (sq : Retract (Bool × Bool) X) :
    Retract (Box (End (Box X))) (End (End X)) :=
  boxArrow ((bit_of_square sq).arrow (Retract.refl X)) (box2 sq)

theorem binary_from_three (g : Good X) (a : Omega (End (End X)))
    (om : Omega (End (End (End X))))
    (cl : Closed Cpo.zero B) (sub : ∀ x ∈ B, Compact x)
    (gen : Generated Cpo.zero B) (inf : B.Infinite) : Nonempty (Gate X) := by
  obtain ⟨sq⟩ := has_square g sub gen inf
  have g₁ := good_of_iterates (omega_down a) a om
  obtain ⟨_,h,b⟩ := binary_of_infinite (b := g.basis) cl (fun _ hx => sub _ hx) gen
    (sparse g (approxAt_retract (Retract.refl X) g₁.alg g₁.fin))
    (fewer_types g (type_budget sq) a om) inf
  exact gate_exists sub h b

end StableBifiniteness

end

/-! ## StableBifiniteness.BoxArity -/
noncomputable section
/-! The extra Boolean argument is moved to the output type. It costs
no additional endomorphism iteration. -/
universe u v w t
namespace StableBifiniteness
variable {D : Type u} {Y : Type v} {W : Type w} {T : Type t}
    [PartialOrder D] [PartialOrder Y] [PartialOrder W] [PartialOrder T]
    [Cpo D] [Cpo Y] [Cpo W] [Cpo T]

def box_arity (r : Retract (D × T) W) (s : Retract Y (T ⇒ₛ D))
    (i : Retract D W) (j : Retract (Box D) W) :
    Retract (Box (End (D ⇒ₛ Y))) (End (End W)) := by
  let z : Retract (D ⇒ₛ Y) (D × T ⇒ₛ D) :=
    ((Retract.refl D).arrow s).trans curryRetract
  let a := z.trans (r.arrow i)
  let b : Retract (Box (D ⇒ₛ Y)) (End W) :=
    (((Retract.refl Bool).arrow z).trans exchangeRetract).trans (r.arrow j)
  exact boxArrow a b

end StableBifiniteness

end

/-! ## StableBifiniteness.TraceSets -/
noncomputable section
/-!
For a compact atom a of Y the events (step x a, x) in the domain of
evaluation are pairwise incompatible. Every subset of these events
gives a stable subidentity on the function space, with a prescribed
bit on every selected step.
-/
universe u v
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
   {a : Y} {x : X}

omit [Cpo X] [Cpo Y] in
theorem compact_pair (kx : Compact x) (ka : Compact a) : Compact (x,a) := by
  intro S t d l h
  obtain ⟨_,⟨u,hu,rfl⟩,l₁⟩ := kx (d.image fst_mono) (prod_fst l) h.1
  obtain ⟨_,⟨v,hv,rfl⟩,l₂⟩ := ka (d.image snd_mono) (prod_snd l) h.2
  obtain ⟨w,hw,uw,vw⟩ := d.up hu hv
  exact ⟨w,hw,l₁.trans uw.1,l₂.trans vw.2⟩

def event (k : Compact x) (a : Y) : (X ⇒ₛ Y) × X := (step k a,x)

theorem event_value (k : Compact x) (a : Y) : Hom.eval (event k a) = a :=
  step_high k a le_rfl

theorem event_le (k : Compact x) (nz : ¬ a ≤ Cpo.zero) {t : (X ⇒ₛ Y) × X}
    (h : t ≤ event k a) (l : a ≤ Hom.eval t) : event k a ≤ t := by
  have xt : x ≤ t.2 := by
    by_contra n
    exact nz (l.trans ((h.1.1 t.2).trans (step_low k a n).le))
  refine ⟨Hom.below le_rfl h.1 ?_,xt⟩
  intro v
  change step k a v ≤ t.1 v
  by_cases b : x ≤ v
  · rw [step_high k a b]
    exact l.trans (t.1.mono (h.2.trans b))
  rw [step_low k a b]
  exact Cpo.bot _

theorem event_local (k : Compact x) (nz : ¬ a ≤ Cpo.zero) {s t : (X ⇒ₛ Y) × X}
    (h : event k a ≤ s) (l : t ≤ s) (r : a ≤ Hom.eval t) : event k a ≤ t :=
  (event_le k nz (Cpo.m.l h l) (Hom.eval.stable h l (event_value k a).ge r)).trans
    (Cpo.m.r h l)

theorem separate_events (ka : Compact a) (nz : ¬ a ≤ Cpo.zero)
    {d : ℕ → X} (inj : Function.Injective d) (k : ∀ i, Compact (d i)) :
    Separate (fun i => event (k i) a) := by
  refine ⟨fun i => compact_pair (step_compact _ ka) (k i),?_⟩
  rintro i j ⟨v,h,l⟩
  apply inj
  exact le_antisymm (event_local (k i) nz h l (event_value (k j) a).ge).2
    (event_local (k j) nz l h (event_value (k i) a).ge).2

theorem traces (at' : Atom a) (ka : Compact a)
    {d : ℕ → X} (inj : Function.Injective d) (k : ∀ i, Compact (d i)) (R : Set ℕ) :
    ∃ Q : End (X ⇒ₛ Y), Q ≤ Hom.ident _ ∧
      ∀ n, a ≤ Q (step (k n) a) (d n) ↔ n ∈ R := by
  classical
  let t := fun i => event (k i) a
  have sep : Separate t := separate_events ka at'.lt.not_ge inj k
  let u := fun i => if i ∈ R then a else Cpo.zero
  have l : ∀ i, u i ≤ a := by
    intro i
    unfold u
    split
    · exact le_rfl
    exact Cpo.bot _
  let p := sep.select u
  have hp : p ≤ Hom.eval := by
    constructor
    · intro v
      by_cases h : ∃ i, t i ≤ v
      · obtain ⟨i,h⟩ := h
        exact (sep.found u h).le.trans ((l i).trans
          ((event_value (k i) a).ge.trans (Hom.eval.mono h)))
      exact (Separate.absent u h).le.trans (Cpo.bot _)
    intro v w z vw zw zv
    by_cases zz : z ≤ Cpo.zero
    · exact zz.trans (Cpo.bot _)
    obtain ⟨i,iw,zi⟩ := sep.trace u zw zz
    have az : a ≤ z :=
      Classical.byContradiction fun n => zz (at'.zero (zi.trans (l i)) n)
    have iv := event_local (k i) at'.lt.not_ge iw vw (az.trans zv)
    exact zi.trans (sep.found u iv).ge
  refine ⟨Hom.curry p,Hom.currying.mono hp,?_⟩
  intro n
  change a ≤ Separate.route t u (t n) ↔ n ∈ R
  rw [sep.found u (le_refl (t n))]
  by_cases b : n ∈ R
  · exact ⟨fun _ => b,fun _ => (ite_eq_left b : u n = a).ge⟩
  exact ⟨fun h => (at'.lt.not_ge (h.trans (ite_eq_right b : u n = Cpo.zero).le)).elim,
    fun h => (b h).elim⟩
end StableBifiniteness

end

/-! ## StableBifiniteness.Counting -/
noncomputable section
/-! Countability at a single higher type suffices for the transfer theorem. -/
universe u v w
namespace StableBifiniteness
open Set
variable {X : Type u} {Y : Type v} {W : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder W] [Cpo X] [Cpo Y] [Cpo W]
    {h : Y} {U : Port → Y} {B : Set X}

theorem counting_transfer (test : Test h U)
    (r : Retract (Box (End (X ⇒ₛ Y))) W) (om : Omega W)
    (cl : Closed Cpo.zero B) (sub : ∀ x ∈ B, Compact x)
    (gen : Generated Cpo.zero B) : B.Finite := by
  by_contra inf
  obtain ⟨S,fin,ks,force⟩ := force_steps test cl sub gen
  let e := Set.Infinite.natEmbedding B inf
  let d := fun n => (e n).val
  have inj : Function.Injective d := fun _ _ h => e.injective (Subtype.ext h)
  have k : ∀ n, Compact (d n) := fun n => sub _ (e n).property
  let a := U .A
  let M := fun n => step (k n) a
  let decode := fun c : W => {n : ℕ | a ≤ r.r c false (M n) (d n)}
  apply no_all_codes om.2 decode
  intro R
  obtain ⟨Q,le,bits⟩ := traces (test.atom .A) (test.compact _ (test.below .A)) inj k R
  obtain ⟨c,hc,recover⟩ := remember r om.1 fin ks le
  refine ⟨c,hc,Set.ext ?_⟩
  intro n
  have eq : r.r c false (M n) = Q (M n) :=
    recover (M n) (fun P p f => (force P p f _ (e n).property .A).at' (k n))
  change a ≤ r.r c false (M n) (d n) ↔ _
  rw [eq]
  exact bits n

end StableBifiniteness

end

/-! ## Further.ThirdLarge -/
noncomputable section
/-! The third endomorphism space suffices in the absence of a finite cofinal family. -/
universe u
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] [Cpo D] {B : Set D} {I : Type} [Finite I]

def ManyIncompatible (X : Type u) [PartialOrder X] : Prop :=
  ∀ I : Type, [Finite I] → ∃ f : I → X, Separate f

theorem small_arity (h : ManyIncompatible D) (R : I → I → Prop)
    (sym : ∀ i j, R i j → R j i) :
    Nonempty (Retract (D × Faces R) (End D)) := by
  obtain ⟨e,d⟩ := h Bool
  let a := e true
  let b := e false
  have ka : Compact a := d.small _
  have kb : Compact b := d.small _
  have n : ¬ Compatible a b := fun ok => (by decide : true ≠ false) (d.apart true false ok)
  let := Fintype.ofFinite I
  obtain ⟨t,sep⟩ := h (Option (I × I))
  let f : Option (I × I) → D × Faces R ⇒ₛ D
    | none => Hom.fst
    | some (i,j) => (Faces.encode R a b i j).comp Hom.snd
  let read := fun i j => (Hom.applyAt (t (some (i,j))) : End D ⇒ₛ D)
  let r : End D ⇒ₛ D × Faces R :=
    (Hom.applyAt (t none)).pair (Faces.decode read sym ka kb n)
  have ri : ∀ x, r (sep.collect f x) = x := by
    intro x
    exact Prod.ext (sep.recover f x none) (Faces.recover read sym ka kb n
      (x := sep.collect f x) (s := x.2) (fun i j => sep.recover f x (some (i,j))))
  exact ⟨⟨sep.collect f,r,ri⟩⟩

theorem closure_of_three_large (h : ManyIncompatible D)
    (g : Good D) (om : Omega (End (End (End D))))
    (cl : Closed Cpo.zero B) (sub : ∀ x ∈ B, Compact x)
    (gen : Generated Cpo.zero B) : B.Finite := by
  by_contra inf
  obtain ⟨G⟩ := binary_from_three g (omega_down om) om cl sub gen inf
  obtain ⟨L⟩ := G.connector
  let A := Circuit.atlas L
  obtain ⟨β,k,j,U,t⟩ := Circuit.intrinsic_test L g
  obtain ⟨r⟩ := small_arity h A.cohere (fun _ _ e => Touch.swap e)
  have nz : ¬ G.p ≤ Cpo.zero := fun v => G.jump.lt.not_ge (v.trans (Cpo.bot _))
  let q := box_arity r (Cone.retract k) (Retract.constant D)
    ((two_retract G.small nz).arrow (Retract.refl D))
  exact inf (counting_transfer t q om cl sub gen)

theorem third_large (h : ManyIncompatible D) (om : Omega (End (End (End D)))) : SB D := by
  have a := omega_down om
  have b := omega_down a
  have c := omega_down b
  have g := good_of_iterates c b a
  exact ⟨c,bifinite_of_closed g (locally_of_finite g fun _ => closure_of_three_large h g om)⟩

theorem third_of_sb (h : SB D) : Omega (End (End (End D))) := by
  have a := h.arrow h
  have b := a.arrow a
  exact (b.arrow b).1

end StableBifiniteness

end

/-! ## Further.Cofinality -/
noncomputable section
/-!
A finite family of mutually incompatible compacts can be enlarged unless
finitely many principal ideals cover the whole carrier.
-/
universe u
namespace StableBifiniteness
open Set

def FiniteCofinal (D : Type u) [PartialOrder D] : Prop :=
  ∃ M : Set D, M.Finite ∧ ∀ x, ∃ y ∈ M, x ≤ y

variable {D : Type u} [PartialOrder D] [Cpo D] {x y z : D}
    {I : Type} [Finite I] {f : I → D}

omit [Cpo D] in
theorem covered_compacts (a : Algebraic D) (m : I → D)
    (all : ∀ x, Compact x → ∃ i, x ≤ m i) : FiniteCofinal D := by
  refine ⟨Set.range m,Set.finite_range m,?_⟩
  intro x
  by_contra h
  have miss : ∀ i ∈ (univ : Set I), ∃ y ∈ Appr x, ¬ y ≤ m i := by
    intro i _
    by_contra no
    exact h ⟨m i,mem_range_self i,(a x).2.2 (fun y hy =>
      Classical.byContradiction fun xy => no ⟨y,hy,xy⟩)⟩
  obtain ⟨y,hy,u⟩ := (a x).1.choose_finite Set.finite_univ (fun i y => ¬ y ≤ m i) miss
    (fun _ _ _ _ _ _ l n e => n (l.trans e))
  obtain ⟨i,yi⟩ := all y hy.1
  exact u i (mem_univ _) yi

omit [Cpo D] in
theorem upper_compacts (a : Algebraic D) (kx : Compact x) (ky : Compact y) (c : Compatible x y) :
    ∃ w, Compact w ∧ x ≤ w ∧ y ≤ w := by
  obtain ⟨z,xz,yz⟩ := c
  obtain ⟨u,hu,xu⟩ := kx (a z).1 (a z).2 xz
  obtain ⟨v,hv,yv⟩ := ky (a z).1 (a z).2 yz
  obtain ⟨w,hw,uw,vw⟩ := (a z).1.up hu hv
  exact ⟨w,hw.1,xu.trans uw,yv.trans vw⟩

theorem covered_by_cones (a : Algebraic D) (d : Separate f)
    (compat : ∀ x, Compact x → ∃ i, Compatible (f i) x)
    (nosplit : ∀ i, ∀ u v, Compact u → Compact v → f i ≤ u → f i ≤ v → Compatible u v) :
    FiniteCofinal D := by
  let C (i : I) := {x | Compact x ∧ f i ≤ x}
  have upper : ∀ i, ∃ w, IsLUB (C i) w := by
    intro i
    apply Cpo.complete
    refine ⟨⟨_,d.small i,le_rfl⟩,?_⟩
    rintro u v ⟨ku,fu⟩ ⟨kv,fv⟩
    obtain ⟨w,kw,uw,vw⟩ := upper_compacts a ku kv (nosplit i u v ku kv fu fv)
    exact ⟨w,⟨kw,fu.trans uw⟩,uw,vw⟩
  choose M h using upper
  apply covered_compacts a M
  intro x kx
  obtain ⟨i,c⟩ := compat x kx
  obtain ⟨w,kw,fw,xw⟩ := upper_compacts a (d.small i) kx c
  exact ⟨i,xw.trans ((h i).1 ⟨kw,fw⟩)⟩

omit [Cpo D] [Finite I] in
theorem Separate.add {a : D} (d : Separate f) (k : Compact a)
    (c : ∀ i, ¬ Compatible (f i) a) {n : ℕ} (e : Fin n ≃ I) :
    ∃ g : Fin (n+1) → D, Separate g := by
  let g : Fin (n+1) → D := Fin.cons a (f ∘ e)
  have g0 : g 0 = a := Fin.cons_zero ..
  have gs : ∀ j, g j.succ = f (e j) := fun _ => Fin.cons_succ ..
  refine ⟨g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rwa [g0]
    | succ i => rw [gs]; exact d.small _
  rintro i j ⟨w,iw,jw⟩
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [g0] at iw
      rw [gs] at jw
      exact (c _ ⟨w,jw,iw⟩).elim
  | succ i =>
    rw [gs] at iw
    cases j using Fin.cases with
    | zero =>
      rw [g0] at jw
      exact (c _ ⟨w,iw,jw⟩).elim
    | succ j =>
      rw [gs] at jw
      exact congrArg Fin.succ (e.injective (d.apart _ _ ⟨w,iw,jw⟩))

theorem unbounded_conflict (a : Algebraic D) (nc : ¬ FiniteCofinal D) :
    ManyIncompatible D := by
  classical
  have aux : ∀ n : ℕ, ∃ f : Fin n → D, Separate f := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨f,d⟩ := ih
      by_cases co : ∀ x, Compact x → ∃ i, Compatible (f i) x
      · have split : ∃ i, ∃ u v, Compact u ∧ Compact v ∧ f i ≤ u ∧ f i ≤ v ∧
            ¬ Compatible u v := by
          by_contra h
          exact nc (covered_by_cones a d co (fun i x y k l fx fy =>
            Classical.byContradiction fun no => h ⟨i,x,y,k,l,fx,fy,no⟩))
        obtain ⟨i,u,v,ku,kv,fu,fv,uv⟩ := split
        let g : Fin n → D := fun j => if j = i then u else f j
        have fg : ∀ j, f j ≤ g j := by
          intro j
          unfold g
          split
          · rename_i h; exact h.symm ▸ fu
          exact le_rfl
        have s : Separate g := by
          refine ⟨?_,?_⟩
          · intro j
            unfold g
            split
            · exact ku
            exact d.small _
          rintro j k ⟨w,jw,kw⟩
          exact d.apart _ _ ⟨w,(fg j).trans jw,(fg k).trans kw⟩
        apply s.add kv _ (Equiv.refl _)
        rintro j ⟨w,jw,vw⟩
        have e := d.apart _ _ ⟨w,(fg j).trans jw,fv.trans vw⟩
        rw [e,show g i = u from ite_eq_left rfl] at jw
        exact uv ⟨w,jw,vw⟩
      obtain ⟨x,hx⟩ := not_forall.mp co
      obtain ⟨kx,miss⟩ := Classical.not_imp.mp hx
      exact d.add kx (fun i c => miss ⟨i,c⟩) (Equiv.refl _)
  intro J _
  let := Fintype.ofFinite J
  obtain ⟨f,h⟩ := aux (Fintype.card J)
  let e := Fintype.equivFin J
  exact ⟨f ∘ e,fun i => h.small _,fun i j c => e.injective (h.apart _ _ c)⟩

theorem third_no_finite_cofinal (h : ¬ FiniteCofinal D) :
    Omega (End (End (End D))) ↔ SB D :=
  ⟨fun a => third_large (unbounded_conflict (omega_down (omega_down (omega_down a))).1 h) a,
    third_of_sb⟩

end StableBifiniteness

end

/-! ## Further.Terminal -/
noncomputable section
/-!
A finite cover forces a terminal choice of bottom for a minimal
infinite closed set. First take a least support under inclusion.
Each candidate for a further bottom then gives a different closed
principal interval. The set of candidates need not be closed.
-/
universe u
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] [Cpo D] {c d x : D} {M A B B₀ : Set D}
    {g : Good D}

def support (M : Set D) (c : D) := {m | m ∈ M ∧ c ≤ m}
def commonPart (M : Set D) (c : D) (B : Set D) :=
  {x | x ∈ B ∧ ∀ m ∈ support M c, x ≤ m}

omit [Cpo D] in
theorem support_mono (cd : c ≤ d) : support M d ⊆ support M c :=
  fun _ h => ⟨h.1,cd.trans h.2⟩

theorem common_closed (all : ∀ x, ∃ m ∈ M, x ≤ m) (cl : Closed c B)
    (hx : x ∈ commonPart M c B) : Icc c x ∈ ClosedParts c B := by
  have cx := cl.above hx.1
  refine ⟨⟨⟨le_rfl,cx⟩,fun _ h => h.1,fun _ _ h l k => ⟨l,k.trans h.2⟩,?_⟩,
    fun _ h => cl.down hx.1 h.1 h.2⟩
  intro a b w ha hb j
  obtain ⟨m,hm,wm⟩ := all w
  have cw : c ≤ w := ha.1.trans j.left
  exact ⟨cw,Cpo.m.least_mub j wm (hx.2 m ⟨hm,cw.trans wm⟩) ha.2 hb.2⟩

theorem common_finite (all : ∀ x, ∃ m ∈ M, x ≤ m) (sp : Sparse g.basis)
    (s : Stage g.basis B₀ c B) : (commonPart M c B).Finite := by
  have inj : Set.InjOn (Icc c) (commonPart M c B) := by
    intro x hx y hy e
    have ax : x ∈ Icc c x := ⟨s.cl.above hx.1,le_rfl⟩
    have ay : y ∈ Icc c y := ⟨s.cl.above hy.1,le_rfl⟩
    rw [e] at ax
    rw [← e] at ay
    exact le_antisymm ax.2 ay.2
  apply Set.Finite.of_finite_image (f := Icc c) _ inj
  apply (sp s.cl s.sub s.gen).subset
  rintro _ ⟨x,hx,rfl⟩
  exact common_closed all s.cl hx

theorem terminal_stage (h : FiniteCofinal D) (sp : Sparse g.basis)
    (cl : Closed Cpo.zero B₀) (sub : ∀ x ∈ B₀, Compact x)
    (gen : Generated Cpo.zero B₀) (inf : B₀.Infinite) :
    ∃ c B, Stage g.basis B₀ c B ∧ ∀ j ∈ B, c < j → ¬ PrimeAt B j := by
  obtain ⟨M,fin,all⟩ := h
  obtain ⟨U,_,s₀⟩ := get_stage sp cl (fun _ h => sub _ h) (Set.Subset.refl _) gen inf
  let T := {S | ∃ d A, Stage g.basis B₀ d A ∧ support M d = S}
  have ft : T.Finite := by
    apply fin.powerset.subset
    rintro S ⟨d,A,_,rfl⟩ _ h
    exact h.1
  obtain ⟨_,⟨c,B,s,rfl⟩,min⟩ := ft.exists_minimal ⟨_,Cpo.zero,U,s₀,rfl⟩
  let R := {d | c ≤ d ∧ ∃ A ⊆ B, Stage g.basis B₀ d A}
  have fr : R.Finite := by
    apply (common_finite all sp s).subset
    rintro d ⟨cd,A,ab,ha⟩
    have v : support M c ⊆ support M d := min ⟨d,A,ha,rfl⟩ (support_mono cd)
    exact ⟨ab ha.cl.base,fun m hm => (v hm).2⟩
  obtain ⟨d,⟨cd,A,ab,t⟩,max⟩ := fr.exists_maximal ⟨c,le_rfl,B,Set.Subset.refl _,s⟩
  refine ⟨d,A,t,?_⟩
  intro j hj dj hp
  obtain ⟨Z,za,z⟩ := t.next sp hj dj hp
  exact dj.not_ge (max ⟨cd.trans dj.le,Z,za.trans ab,z⟩ dj.le)

end StableBifiniteness

end

/-! ## Further.InCone -/
noncomputable section
/-! Moving a closed set with a raised bottom to its actual upper cone. -/
universe u
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] [Cpo D] {c : D} {B A : Set D}
  {g : Good D}

namespace Cone
variable {x y z : Cone c}

omit [Cpo D] in
theorem mub : Mub x y z ↔ Mub x.val y.val z.val := by
  constructor
  · intro m
    exact ⟨m.left,m.right,fun t l r k =>
      m.least (x := (⟨t,x.property.trans l⟩ : Cone c)) l r k⟩
  intro m
  exact ⟨m.left,m.right,fun _ l r k => m.least l r k⟩

def inside (c : D) (B : Set D) : Set (Cone c) := {x | x.val ∈ B}

omit [Cpo D] in
theorem image_inside (cl : Closed c B) : Subtype.val '' inside c B = B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx
  exact fun x h => ⟨⟨x,cl.above h⟩,h,rfl⟩

theorem closed (cl : Closed c B) : Closed Cpo.zero (inside c B) :=
  ⟨cl.base,fun _ _ => Cpo.bot _,fun x _ h _ l => cl.down h x.property l,
    fun _ _ _ h k m => cl.join h k (mub.mp m)⟩

theorem project_closed {T : Set (Cone c)} (cl : Closed Cpo.zero T) :
    Closed c (Subtype.val '' T) := by
  refine ⟨⟨Cpo.zero,cl.base,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro x _ ⟨y,hy,rfl⟩ cx xy
    exact ⟨⟨x,cx⟩,cl.down hy (Cpo.bot _) xy,rfl⟩
  rintro _ _ z ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ m
  exact ⟨⟨z,x.property.trans m.left⟩,cl.join hx hy (mub.mpr m),rfl⟩

theorem generated (cl : Closed c B) (gen : Generated c B) :
    Generated Cpo.zero (inside c B) := by
  obtain ⟨S,f,sb,least⟩ := gen
  refine ⟨inside c S,f.preimage (Set.injOn_of_injective Subtype.val_injective),
    fun _ h => sb h,?_⟩
  intro T closed st x hx
  have sub : S ⊆ Subtype.val '' T := fun a ha =>
    ⟨⟨a,cl.above (sb ha)⟩,st ha,rfl⟩
  obtain ⟨y,hy,e⟩ := least _ (project_closed closed) sub hx
  exact (Subtype.ext e : y = x) ▸ hy

omit [Cpo D] in
theorem project_prime (cl : Closed c B) (p : PrimeAt (inside c B) x) :
    PrimeAt B x.val := by
  intro a b w ha hb m l
  exact p (x := ⟨a,cl.above ha⟩) (y := ⟨b,cl.above hb⟩)
    (w := ⟨w,(cl.above ha).trans m.left⟩) ha hb (mub.mpr m) l

theorem no_prime (cl : Closed c B) (nop : ∀ j ∈ B, c < j → ¬ PrimeAt B j) :
    ∀ j ∈ inside c B, Cpo.zero < j → ¬ PrimeAt (inside c B) j :=
  fun j hj cj p => nop j.val hj cj (project_prime cl p)

omit [Cpo D] in
theorem infinite (cl : Closed c B) (inf : B.Infinite) : (inside c B).Infinite := by
  intro f
  have q := f.image Subtype.val
  rw [image_inside cl] at q
  exact inf q

end Cone

variable {Y : Type u} [PartialOrder Y] [Cpo Y]
def interval_retract (sq : Retract (Bool × Bool) D) (r : Retract Y D) :
    Retract (Box Y) (End D) := (bit_of_square sq).arrow r

def cone_budget (sq : Retract (Bool × Bool) D) (r : Retract Y D) :
    Retract (Box (End (Box Y))) (End (End D)) :=
  boxArrow (interval_retract sq r) (curryRetract.trans (sq.arrow r))

def end_budget (sq : Retract (Bool × Bool) D) (r : Retract Y D) :
    Retract (Box (End (End Y))) (End (End (End D))) :=
  boxArrow ((r.arrow r).trans (Retract.constant (End D)))
    (exchangeRetract.trans ((r.trans (Retract.constant D)).arrow (interval_retract sq r)))

end StableBifiniteness

end

/-! ## Further.AtomicGate -/
noncomputable section
/-!
If no nonbottom element is prime, any selected atom can be reached
from a uniform binary implication. Work with the relative classes of
the chosen cone throughout.
-/
universe u
namespace StableBifiniteness
open Set

variable {Y : Type u} [PartialOrder Y] [Cpo Y]
    {B : Set Y} {p q : Y × Y} {g : Good Y}

theorem contains_atom (g : Good Y) (cl : Closed Cpo.zero B)
    (sub : ∀ x ∈ B, Compact x) (inf : B.Infinite) :
    ∃ a ∈ B, Atom a := by
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp
    (show ¬ B ⊆ {Cpo.zero} from fun u => inf ((Set.finite_singleton _).subset u))
  let A := {t | t ≤ x ∧ ¬ t ≤ Cpo.zero}
  have ax : x ∈ A := ⟨le_rfl,fun e => nx (le_antisymm e (Cpo.bot _))⟩
  have f : A.Finite := (g.fin x (sub x hx)).subset fun _ h => h.1
  obtain ⟨a,⟨l,k⟩,mn⟩ := f.exists_minimal ⟨x,ax⟩
  refine ⟨a,cl.down hx (Cpo.bot _) l,le_rfl,lt_of_le_not_ge (Cpo.bot _) k,?_⟩
  intro b _ ba
  by_contra n
  exact ba.not_ge (mn ⟨ba.le.trans l,n⟩ ba.le)

theorem split_at_top (cl : Closed Cpo.zero B) (sub : B ⊆ g.basis.K)
    (hp : p ∈ Roles Cpo.zero B)
    (max : Maximal (· ∈ Colors Cpo.m Cpo.zero B) (ClassSet Cpo.m Cpo.zero B p))
    (s : Split Cpo.m Cpo.zero B p) : Binary Cpo.m Cpo.zero B p := by
  obtain ⟨u,hu,v,hv,m⟩ := many_of_split cl sub hp s
  obtain ⟨l,r⟩ := many_implies cl sub hu hv hp m
  exact uniformity hu hv hp m
    (flow_of_class cl sub hp hu (max.2 ⟨u,hu,rfl⟩ l))
    (flow_of_class cl sub hp hv (max.2 ⟨v,hv,rfl⟩ r))

theorem same_class_binary (cl : Closed Cpo.zero B) (sub : B ⊆ g.basis.K)
    (hp : p ∈ Roles Cpo.zero B) (hq : q ∈ Roles Cpo.zero B)
    (max : Maximal (· ∈ Colors Cpo.m Cpo.zero B) (ClassSet Cpo.m Cpo.zero B p))
    (eq : ClassSet Cpo.m Cpo.zero B p = ClassSet Cpo.m Cpo.zero B q)
    (n : p ≠ q) : ∃ r ∈ Roles Cpo.zero B,
       ClassSet Cpo.m Cpo.zero B p = ClassSet Cpo.m Cpo.zero B r ∧
       Binary Cpo.m Cpo.zero B r := by
  have a := flow_of_class cl sub hp hq eq.ge
  have b := flow_of_class cl sub hq hp eq.le
  by_cases l : p.2 ≤ q.2
  · have h : ¬ q.2 ≤ p.2 := by
      intro k
      have e := le_antisymm l k
      have j : Jump Cpo.zero p.2 q.1 := e.symm ▸ hq.2
      exact n (Prod.ext (hp.2.unique j) e)
    refine ⟨q,hq,eq,split_at_top cl sub hq ?_ (loop_split hq hp h b a)⟩
    rwa [← eq]
  exact ⟨p,hp,rfl,split_at_top cl sub hp max (loop_split hp hq l a b)⟩

theorem binary_to_atom (cl : Closed Cpo.zero B) (sub : B ⊆ g.basis.K)
    (gen : Generated Cpo.zero B) (few : FewColors g.basis)
    (nop : ∀ j ∈ B, Cpo.zero < j → ¬ PrimeAt B j)
    {a : Y} (ha : a ∈ B) (at' : Atom a) :
    ∃ p ∈ Roles Cpo.zero B, Binary Cpo.m Cpo.zero B p ∧
      Flow Cpo.m Cpo.zero B p (Cpo.zero,a) := by
  let u : Y × Y := (Cpo.zero,a)
  have hu : u ∈ Roles Cpo.zero B := ⟨ha,at'⟩
  have f : (Colors Cpo.m Cpo.zero B).Finite := few cl sub gen
  obtain ⟨_,up,⟨p,hp,rfl⟩,max⟩ := f.exists_le_maximal
    (show ClassSet Cpo.m Cpo.zero B u ∈ Colors Cpo.m Cpo.zero B from ⟨u,hu,rfl⟩)
  have other : ∃ q ∈ Roles Cpo.zero B, ClassSet Cpo.m Cpo.zero B p ⊆
      ClassSet Cpo.m Cpo.zero B q ∧ p ≠ q := by
    by_contra h
    apply nop _ hp.1 (lt_of_le_of_lt hp.2.base hp.2.lt)
    exact prime_of_unique cl sub hp (fun q hq l => Classical.byContradiction fun ne =>
      h ⟨q,hq,l,Ne.symm ne⟩)
  obtain ⟨q,hq,l,n⟩ := other
  have eq := Set.Subset.antisymm l (max ⟨q,hq,rfl⟩ l)
  obtain ⟨r,hr,e,b⟩ := same_class_binary cl sub hp hq ⟨⟨p,hp,rfl⟩,max⟩ eq n
  exact ⟨r,hr,b,flow_of_class cl sub hr hu (up.trans e.le)⟩

end StableBifiniteness

end

/-! ## Further.Coordinates -/
noncomputable section
/-!
Stable projections of a function space act on each coordinate of a
family of sections. The constant used in an edge restriction need not
be compatible in the stable order with the map being restricted.
-/
universe u v
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
    {w a b : Y} {f : X ⇒ₛ Y} {P : End (X ⇒ₛ Y)}

def Hom.cutAt (bound : ∀ t, f t ≤ w) (aw : a ≤ w) : X ⇒ₛ Y where
  val := fun t => f t ⊓ₛ a
  mono := fun s t h => Cpo.m.mono (bound t) aw (f.mono h) le_rfl
  cont := by
    intro S x y d l h
    rw [Cpo.m.swap (bound x) aw]
    apply Cpo.continuous (d.image f.mono) (f.lub d l) (bound x) aw
    rintro _ ⟨s,hs,rfl⟩
    rw [Cpo.m.swap aw (bound s)]
    exact h s hs
  stable := by
    intro s t v z sv tv zs zt
    have h := f.stable sv tv (zs.trans (Cpo.m.l (bound s) aw)) (zt.trans (Cpo.m.l (bound t) aw))
    exact Cpo.m.lb (bound _) aw h (zs.trans (Cpo.m.r (bound s) aw))

theorem Hom.cutAt_le (bound : ∀ t, f t ≤ w) (aw : a ≤ w) : cutAt bound aw ≤ f :=
  ⟨fun x => Cpo.m.l (bound x) aw,fun x y _ _ z h =>
    Cpo.m.lb (bound x) aw h (z.trans (Cpo.m.r (bound y) aw))⟩

theorem coordinate_cut (hp : P ≤ Hom.ident _) (bound : ∀ t, f t ≤ w)
    (aw : a ≤ w) (t : X) : P (Hom.cutAt bound aw) t = P f t ⊓ₛ a := by
  have l := Hom.cutAt_le bound aw
  have lf : P f ≤ f := hp.1 _
  have pt := (lf.1 t).trans (bound t)
  have ht : P (Hom.cutAt bound aw) ≤ Hom.cutAt bound aw := hp.1 _
  apply le_antisymm (Cpo.m.lb pt aw ((P.mono l).1 t)
    ((ht.1 t).trans (Cpo.m.r (bound t) aw)))
  have e : P (Hom.cutAt bound aw) = P f ⊓ₛ Hom.cutAt bound aw := Hom.restrict hp l
  rw [e,Hom.meet_app lf l]
  exact Cpo.m.lb (lf.1 t) (l.1 t) (Cpo.m.l pt aw)
    (Cpo.m.lb (bound t) aw ((Cpo.m.l pt aw).trans (lf.1 t)) (Cpo.m.r pt aw))

variable {T : Diagram Y} {B : Set Y} {c : Y}

theorem Tree.coordinates (tree : Tree Cpo.m c B T) (hp : P ≤ Hom.ident _)
    (F : T.V → X ⇒ₛ Y) (ok : ∀ t : X, T.sat (fun i => F i t)) (t : X) :
    T.sat (fun i => P (F i) t) := by
  induction tree with
  | pt hx =>
    exact (show P (F ()) ≤ F () from hp.1 _).1 t |>.trans (ok t)
  | @link A D ta td i j e ce ae de l r =>
    let U := fun k : A.V => F (.inl k)
    let V := fun k : D.V => F (.inr k)
    have a : ∀ x : X, A.sat (fun k => U k x) := fun x => (ok x).1
    have d : ∀ x : X, D.sat (fun k => V k x) := fun x => (ok x).2.1
    have ai : ∀ x, U i x ≤ A.w i := fun x => ta.bound (a x) i
    have dj : ∀ x, V j x ≤ D.w j := fun x => td.bound (d x) j
    have eq : Hom.cutAt ai ae = Hom.cutAt dj de := Hom.ext fun x => (ok x).2.2
    refine ⟨l U a,r V d,?_⟩
    change P (U i) t ⊓ₛ e = P (V j) t ⊓ₛ e
    rw [← coordinate_cut hp ai ae,← coordinate_cut hp dj de,eq]

def OnConstants (P : End (X ⇒ₛ Y)) (L : Set Y) :=
  ∀ a ∈ L, P (Hom.const X a) = Hom.const X a

theorem OnConstants.above {g : T.V → Y} (fix : OnConstants P (range g))
    (F : T.V → X ⇒ₛ Y) (low : ∀ t : X, g ≤ fun i => F i t) (t : X) :
    g ≤ fun i => P (F i) t := by
  intro i
  have l : Hom.const X (g i) ≤ F i := Hom.const_le (fun x => low x i)
  have h := P.mono l
  rw [fix _ (mem_range_self i)] at h
  exact h.1 t

theorem OnConstants.subset {S L : Set Y} (fix : OnConstants P S) (l : L ⊆ S) :
    OnConstants P L := fun x h => fix x (l h)

end StableBifiniteness

end

/-! ## Further.GateJoin -/
noncomputable section
/-! Minimal upper bounds of thresholds can be computed using the same
single type at each site. No realization of the tree as an ideal is used. -/
universe u v
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
    {x y w : X} {a b : Y} {P : End (X ⇒ₛ Y)}

/-- Agreement at one upper argument suffices for a two-valued step. -/
theorem saturated_step (hp : P ≤ Hom.ident _) (k : Compact x) (l : a ≤ b)
    (e : x ≤ w) (h : b ≤ P (threshold k l) w) :
    P (threshold k l) = threshold k l := by
  let f := threshold k l
  have pf : P f ≤ f := hp.1 f
  have eq : P f w = f w := le_antisymm (pf.1 w) ((high k l e).le.trans h)
  have atx := Hom.agree pf le_rfl e eq
  have at0 := Hom.agree pf le_rfl (Cpo.bot w) eq
  apply le_antisymm pf
  apply Hom.below le_rfl pf
  intro t
  by_cases xt : x ≤ t
  · exact (high k l xt).le.trans ((high k l le_rfl).ge.trans (atx.ge.trans ((P f).mono xt)))
  have z : ¬ x ≤ Cpo.zero := fun h => xt (h.trans (Cpo.bot _))
  exact (low k l xt).le.trans ((low k l z).ge.trans (at0.ge.trans ((P f).mono (Cpo.bot t))))

theorem restrict_at_mub (kx : Compact x) (ky : Compact y) (k : Compact w)
    (m : Mub x y w) (l : a ≤ b) {f : X ⇒ₛ Y}
    (val : ∀ t, f t = rect a a a b (testBit kx t,testBit ky t)) :
    threshold k l ≤ f := by
  have bottom : ∀ t, a ≤ f t := by
    intro t
    rw [val]
    cases testBit kx t <;> cases testBit ky t <;> first | exact le_rfl | exact l
  have top : ∀ t, w ≤ t → b ≤ f t := by
    intro t e
    rw [val,bitOn kx (m.left.trans e),bitOn ky (m.right.trans e)]
    exact le_rfl
  refine ⟨?_,?_⟩
  · intro t
    by_cases h : w ≤ t
    · exact (high k l h).le.trans (top t h)
    exact (low k l h).le.trans (bottom t)
  intro s t z st zf zs
  by_cases sw : w ≤ s
  · rwa [high k l sw,← high k l (sw.trans st)]
  rw [low k l sw]
  by_cases tw : w ≤ t
  · rw [val] at zs
    by_cases xs : x ≤ s
    · have ns : ¬ y ≤ s := fun ys => sw (Cpo.m.least_mub m tw st xs ys)
      rw [bitOff ky ns,bitOn kx xs] at zs
      exact zs
    rw [bitOff kx xs] at zs
    cases h : testBit ky s <;> rw [h] at zs <;> exact zs
  rwa [low k l tw] at zf

namespace Gate
variable (G : Gate Y)

def Held (P : End (X ⇒ₛ Y)) (x : X) :=
  ∃ k : Compact x, P (threshold k G.jump.lt.le) = threshold k G.jump.lt.le

theorem Held.at' {G : Gate Y} (h : G.Held P x) (k : Compact x) :
    P (threshold k G.jump.lt.le) = threshold k G.jump.lt.le := h.choose_spec

theorem merge (hp : P ≤ Hom.ident _) (fix : OnConstants P (range G.g))
    (fx : G.Held P x) (fy : G.Held P y) (k : Compact w) (m : Mub x y w) :
    G.Held P w := by
  obtain ⟨L,hL,gL,al,bl,cl⟩ := G.witness_A
  obtain ⟨R,hR,gR,ar,br,cr⟩ := G.witness_B
  let kx := fx.choose
  let ky := fy.choose
  let F := fun i => twoSteps kx ky (G.tree.bound hL i) (G.tree.bound hR i)
  have formula : ∀ i t, F i t =
      rect (L i ⊓ₛ R i) (L i) (R i) (G.X.w i) (testBit kx t,testBit ky t) :=
    fun i t => twoSteps_app _ _ _ _ _
  have ok : ∀ t, G.X.sat (fun i => F i t) ∧ G.g ≤ fun i => F i t := by
    intro t
    simp only [formula]
    cases testBit kx t <;> cases testBit ky t
    · exact ⟨G.tree.cap hL hR,fun i =>
        Cpo.m.lb (G.tree.bound hL i) (G.tree.bound hR i) (gL i) (gR i)⟩
    · exact ⟨hR,gR⟩
    · exact ⟨hL,gL⟩
    exact ⟨G.tree.top,G.tree.bound G.good⟩
  have spec : ∀ i t, F (G.site i) t =
      rect (G.pick L i ⊓ₛ G.pick R i) (G.pick L i) (G.pick R i) G.p
        (testBit kx t,testBit ky t) := by
    intro i t
    rw [formula,G.label]
  have first : F (G.site .A) = threshold kx G.jump.lt.le := by
    apply Hom.ext
    intro t
    rw [spec,al,ar,Cpo.m.cap_right G.jump.lt.le]
    by_cases h : x ≤ t
    · rw [bitOn kx h,high kx _ h]
      cases testBit ky t <;> rfl
    rw [bitOff kx h,StableBifiniteness.low kx _ h]
    cases testBit ky t <;> rfl
  have second : F (G.site .B) = threshold ky G.jump.lt.le := by
    apply Hom.ext
    intro t
    rw [spec,bl,br,Cpo.m.cap_left G.jump.lt.le]
    by_cases h : y ≤ t
    · rw [bitOn ky h,high ky _ h]
      cases testBit kx t <;> rfl
    rw [bitOff ky h,StableBifiniteness.low ky _ h]
    cases testBit kx t <;> rfl
  have e := G.tree.coordinates hp F (fun t => (ok t).1) w
  have low := fix.above F (fun t => (ok t).2) w
  have a : G.p ≤ P (F (G.site .A)) w := by
    rw [first,fx.at' kx,high _ _ m.left]
  have b : G.p ≤ P (F (G.site .B)) w := by
    rw [second,fy.at' ky,high _ _ m.right]
  have c := G.both.1 _ e low a b
  have le : threshold k G.jump.lt.le ≤ F (G.site .C) := by
    apply restrict_at_mub kx ky k m G.jump.lt.le
    intro t
    rw [spec,cl,cr,Cpo.m.cap_left le_rfl]
  refine ⟨k,saturated_step hp k G.jump.lt.le le_rfl ?_⟩
  have eq : P (threshold k G.jump.lt.le) = P (F (G.site .C)) ⊓ₛ threshold k G.jump.lt.le :=
    Hom.restrict hp le
  rw [eq,Hom.meet_app (show P (F (G.site .C)) ≤ F (G.site .C)
    from hp.1 _) le]
  exact Cpo.m.lb ((show P (F (G.site .C)) ≤ F (G.site .C) from hp.1 _).1 w)
    (le.1 w) c (high k _ le_rfl).ge

end Gate
end StableBifiniteness

end

/-! ## Further.GateDown -/
noncomputable section
/-!
The same binary implication also propagates a threshold downwards.
Either the output forces an input, or both inputs can stay low while
the output is high. This removes the extra strict implication.
-/
universe u v
namespace StableBifiniteness.Gate
open Set

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
    {x z : X} {P : End (X ⇒ₛ Y)} (G : Gate Y)

theorem lower_test :
    ∃ T, G.X.sat T ∧ G.g ≤ T ∧ ∃ j, G.pick T j = G.p ∧
      ∀ s, G.X.sat s → G.g ≤ s →
        (∀ i, G.pick T i = G.u → G.p ≤ G.pick s i) → G.p ≤ G.pick s j := by
  by_cases ac : Forces G.X G.g (G.site .C) G.p (G.site .A) G.p
  · obtain ⟨L,h,gl,al,_,cl⟩ := G.witness_A
    exact ⟨L,h,gl,.A,al,fun s hs gs hit => ac s hs gs (hit .C cl)⟩
  by_cases bc : Forces G.X G.g (G.site .C) G.p (G.site .B) G.p
  · obtain ⟨R,h,gr,_,br,cr⟩ := G.witness_B
    exact ⟨R,h,gr,.B,br,fun s hs gs hit => bc s hs gs (hit .C cr)⟩
  obtain ⟨L,hL,gL,cL,aL⟩ := Forces.failure ac
  obtain ⟨R,hR,gR,cR,bR⟩ := Forces.failure bc
  let T := fun i => L i ⊓ₛ R i
  have hT : G.X.sat T := G.tree.cap hL hR
  have gT : G.g ≤ T := fun i => Cpo.m.lb (G.tree.bound hL i) (G.tree.bound hR i) (gL i) (gR i)
  have tA : G.pick T .A = G.u :=
    G.is_low hT gT (fun e => aL (e.trans (Cpo.m.l (G.tree.bound hL _) (G.tree.bound hR _))))
  have tB : G.pick T .B = G.u :=
    G.is_low hT gT (fun e => bR (e.trans (Cpo.m.r (G.tree.bound hL _) (G.tree.bound hR _))))
  have tC : G.pick T .C = G.p := le_antisymm (G.limit hT .C)
    (Cpo.m.lb (G.tree.bound hL _) (G.tree.bound hR _) cL cR)
  exact ⟨T,hT,gT,.C,tC,fun s hs gs hit => G.both.1 s hs gs (hit .A tA) (hit .B tB)⟩

theorem move_down (hp : P ≤ Hom.ident _) (fix : OnConstants P (range G.g))
    (fx : G.Held P x) (kz : Compact z) (zx : z ≤ x) : G.Held P z := by
  obtain ⟨T,hT,gT,j,tj,law⟩ := G.lower_test
  let k := fx.choose
  let F (i : G.X.V) := twoSteps k kz (G.tree.bound G.good i) (G.tree.bound hT i)
  have first : ∀ i t, x ≤ t → F i t = G.X.w i := by
    intro i t e
    unfold F
    rw [twoSteps_app,bitOn k e,bitOn kz (zx.trans e)]
    rfl
  have mid : ∀ i t, z ≤ t → ¬ x ≤ t → F i t = T i := by
    intro i t a b
    unfold F
    rw [twoSteps_app,bitOff k b,bitOn kz a]
    rfl
  have last : ∀ i t, ¬ z ≤ t → F i t = G.g i := by
    intro i t e
    unfold F
    rw [twoSteps_app,bitOff k (fun h => e (zx.trans h)),bitOff kz e]
    exact Cpo.m.cap_left (gT i)
  have ok : ∀ t, G.X.sat (fun i => F i t) ∧ G.g ≤ fun i => F i t := by
    intro t
    by_cases a : x ≤ t
    · rw [show (fun i => F i t) = G.X.w from funext fun i => first i t a]
      exact ⟨G.tree.top,G.tree.bound G.good⟩
    by_cases b : z ≤ t
    · rw [show (fun i => F i t) = T from funext fun i => mid i t b a]
      exact ⟨hT,gT⟩
    rw [show (fun i => F i t) = G.g from funext fun i => last i t b]
    exact ⟨G.good,le_rfl⟩
  have early : ∀ i, G.pick T i = G.u → F (G.site i) = threshold k G.jump.lt.le := by
    intro i ti
    apply Hom.ext
    intro t
    by_cases h : x ≤ t
    · rw [first _ _ h,G.label,high _ _ h]
    rw [StableBifiniteness.low k _ h]
    by_cases e : z ≤ t
    · exact (mid _ t e h).trans ti
    exact (last _ t e).trans (G.low _)
  have output : F (G.site j) = threshold kz G.jump.lt.le := by
    apply Hom.ext
    intro t
    by_cases e : z ≤ t
    · rw [high _ _ e]
      by_cases h : x ≤ t
      · exact (first _ t h).trans (G.label _)
      exact (mid _ t e h).trans tj
    rw [StableBifiniteness.low kz _ e]
    exact (last _ t e).trans (G.low _)
  have e := G.tree.coordinates hp F (fun t => (ok t).1) x
  have below := fix.above F (fun t => (ok t).2) x
  have hit : G.p ≤ P (F (G.site j)) x := by
    apply law _ e below
    intro i ti
    change G.p ≤ P (F (G.site i)) x
    rw [early i ti,fx.at' k,high _ _ le_rfl]
  rw [output] at hit
  exact ⟨kz,saturated_step hp kz G.jump.lt.le zx hit⟩

end StableBifiniteness.Gate

end

/-! ## Further.GateForce -/
noncomputable section
/-!
A single gate and a directed implication into an atom suffice to count
all the thresholds in a finitely generated closure.
-/
universe u v w
namespace StableBifiniteness
open Set

variable {X : Type u} {Y : Type v} {W : Type w}
    [PartialOrder X] [PartialOrder Y] [PartialOrder W] [Cpo X] [Cpo Y] [Cpo W]
    {B : Set X} {A : Set Y} {a : Y}

theorem gate_with_flow {p : Y × Y} (sub : ∀ y ∈ A, Compact y)
    (h : p ∈ Roles Cpo.zero A) (b : Binary Cpo.m Cpo.zero A p)
    (flow : Flow Cpo.m Cpo.zero A p (Cpo.zero,a)) :
    ∃ G : Gate Y, Flow Cpo.m Cpo.zero A (G.u,G.p) (Cpo.zero,a) := by
  obtain ⟨T,t,g,hg,i,j,k,wi,wj,wk,gi,gj,gk,q⟩ := b
  let s : Port → T.V
    | .A => i
    | .B => j
    | .C => k
  exact ⟨⟨p.2,p.1,h.2,T,t.weaken le_rfl (fun _ h => sub _ h),s,
    by rintro (_|_|_);exact wi;exact wj;exact wk,
    g,hg.1,by rintro (_|_|_);exact gi;exact gj;exact gk,q⟩,flow⟩

theorem Gate.to_step {G : Gate Y} {T : Diagram Y} {g : T.V → Y} {i j : T.V}
    (tree : Tree Cpo.m Cpo.zero A T) (hg : T.sat g)
    (wi : T.w i = G.p) (gi : g i = G.u) (wj : T.w j = a) (gj : g j = Cpo.zero)
    (drive : Forces T g i G.p j a) {P : End (X ⇒ₛ Y)} (hp : P ≤ Hom.ident _)
    (fix : OnConstants P (range g)) {x : X} (held : G.Held P x) : Fixes P x a := by
  let k := held.choose
  let F (m : T.V) := threshold k (tree.bound hg m)
  have ok : ∀ t, T.sat (fun m => F m t) ∧ g ≤ fun m => F m t := by
    intro t
    by_cases xt : x ≤ t
    · rw [show (fun m => F m t) = T.w from funext fun m => high k _ xt]
      exact ⟨tree.top,tree.bound hg⟩
    rw [show (fun m => F m t) = g from funext fun m => StableBifiniteness.low k _ xt]
    exact ⟨hg,le_rfl⟩
  have input : F i = threshold k G.jump.lt.le := by
    apply Hom.ext
    intro t
    by_cases h : x ≤ t
    · exact (high k _ h).trans (wi.trans (high k _ h).symm)
    exact (StableBifiniteness.low k _ h).trans (gi.trans (StableBifiniteness.low k _ h).symm)
  have output : F j = step k a := by
    apply Hom.ext
    intro t
    by_cases h : x ≤ t
    · exact (high k _ h).trans (wj.trans (step_high k _ h).symm)
    exact (StableBifiniteness.low k _ h).trans (gj.trans (step_low k _ h).symm)
  have hit : G.p ≤ P (F i) x := by rw [input,held.at' k,high _ _ le_rfl]
  have h : a ≤ P (F j) x := drive _ (tree.coordinates hp F (fun t => (ok t).1) x)
    (fix.above F (fun t => (ok t).2) x) hit
  rw [output] at h
  exact ⟨k,saturated_step hp k (Cpo.bot a) le_rfl h⟩

theorem Gate.all_steps (G : Gate Y) (good : Good Y)
    (flow : Flow Cpo.m Cpo.zero A (G.u,G.p) (Cpo.zero,a))
    (comp : ∀ y ∈ A, Compact y)
    (cl : Closed Cpo.zero B) (sub : ∀ x ∈ B, Compact x) (gen : Generated Cpo.zero B) :
    ∃ S : Set (X ⇒ₛ Y), S.Finite ∧ (∀ f ∈ S, Compact f) ∧
      ∀ P : End (X ⇒ₛ Y), P ≤ Hom.ident _ → (∀ f ∈ S, P f = f) →
        ∀ x ∈ B, Fixes P x a := by
  obtain ⟨D,t,g,hg,i,j,wi,gi,wj,gj,drive⟩ := flow
  obtain ⟨S,fs,sb,gs⟩ := gen
  let T := insert Cpo.zero S
  have tb : T ⊆ B := Set.insert_subset cl.base sb
  have ft : T.Finite := fs.insert _
  let := ft.to_subtype
  let E := fun x : T => threshold (sub x (tb x.property)) G.jump.lt.le
  let K := range G.g ∪ range g
  let L := Hom.const X '' K ∪ range E
  have fk : K.Finite := (Set.finite_range _).union (Set.finite_range _)
  have small : ∀ f ∈ L, Compact f := by
    rintro _ (⟨y,hy,rfl⟩|⟨x,rfl⟩)
    · apply compact_const
      rcases hy with ⟨v,rfl⟩|⟨v,rfl⟩
      · exact good.fin.below good.alg (G.tree.label v) (G.tree.bound G.good v)
      exact good.fin.below good.alg (comp _ (t.label v)) (t.bound hg.1 v)
    exact threshold_compact _ _ (good.fin.below good.alg G.small G.jump.lt.le) G.small
  refine ⟨L,(fk.image _).union (Set.finite_range _),small,?_⟩
  intro P hp fixed
  have f : OnConstants P K := fun y hy => fixed _ (Or.inl ⟨y,hy,rfl⟩)
  have k := f.subset (show range G.g ⊆ K from Set.subset_union_left)
  let U := {x | x ∈ B ∧ G.Held P x}
  have tu : T ⊆ U := fun x hx => ⟨tb hx,sub x (tb hx),
    fixed _ (Or.inr ⟨⟨x,hx⟩,rfl⟩)⟩
  have cu : Closed Cpo.zero U := by
    refine ⟨tu (Set.mem_insert _ _),fun _ _ => Cpo.bot _,?_,?_⟩
    · intro x y hy cx xy
      have xb := cl.down hy.1 cx xy
      exact ⟨xb,G.move_down hp k hy.2 (sub _ xb) xy⟩
    intro x y w hx hy m
    have wb := cl.join hx.1 hy.1 m
    exact ⟨wb,G.merge hp k hx.2 hy.2 (sub _ wb) m⟩
  have bu := gs U cu (fun x hx => tu (Set.mem_insert_of_mem _ hx))
  intro x hx
  exact Gate.to_step (G := G) (i := i) (j := j) t hg.1 wi gi wj gj drive hp
    (f.subset Set.subset_union_right) (bu hx).2

theorem count_forced (at' : Atom a) (ca : Compact a)
    (r : Retract (Box (End (X ⇒ₛ Y))) W) (om : Omega W)
    (sub : ∀ x ∈ B, Compact x)
    (forced : ∃ S : Set (X ⇒ₛ Y), S.Finite ∧ (∀ f ∈ S, Compact f) ∧
      ∀ P : End (X ⇒ₛ Y), P ≤ Hom.ident _ → (∀ f ∈ S, P f = f) →
        ∀ x ∈ B, Fixes P x a) : B.Finite := by
  by_contra inf
  obtain ⟨S,fin,ks,force⟩ := forced
  let e := Set.Infinite.natEmbedding B inf
  let d := fun n => (e n).val
  have inj : Function.Injective d := fun _ _ h => e.injective (Subtype.ext h)
  have k : ∀ n, Compact (d n) := fun n => sub _ (e n).property
  let M := fun n => step (k n) a
  let decode := fun c : W => {n : ℕ | a ≤ r.r c false (M n) (d n)}
  apply no_all_codes om.2 decode
  intro R
  obtain ⟨Q,le,bits⟩ := traces at' ca inj k R
  obtain ⟨c,hc,recover⟩ := remember r om.1 fin ks le
  refine ⟨c,hc,Set.ext ?_⟩
  intro n
  have eq : r.r c false (M n) = Q (M n) :=
    recover (M n) (fun P p f => (force P p f _ (e n).property).at' (k n))
  change a ≤ r.r c false (M n) (d n) ↔ _
  rw [eq]
  exact bits n

end StableBifiniteness

end

/-! ## Further.Third -/
noncomputable section
/-!
The third stable endomorphism space characterizes the countably based
stable bifinites. The two cases use different ways of realizing the
needed atomic test. No hypothesis on the original space beyond the
pointed meet-cpo axioms is required.
-/
universe u
namespace StableBifiniteness
open Set

variable {D : Type u} [PartialOrder D] [Cpo D] {B : Set D}

theorem prime_needed {Y : Type u} [PartialOrder Y] [Cpo Y]
    (sq : Retract (Bool × Bool) D) (r : Retract Y D)
    (om : Omega (End (End (End D)))) {A : Set Y}
    (cl : Closed Cpo.zero A) (sub : ∀ x ∈ A, Compact x)
    (gen : Generated Cpo.zero A) (inf : A.Infinite)
    (no : ∀ j ∈ A, Cpo.zero < j → ¬ PrimeAt A j) : False := by
  have b := omega_down om
  have g := regular_box (interval_retract sq r) (omega_down b) b
  have few : FewColors g.basis := by
    intro d L hd
    exact fewer_types g (cone_budget sq r) b om hd
  obtain ⟨a,ha,atom⟩ := contains_atom g cl sub inf
  obtain ⟨p,hp,h,f⟩ := binary_to_atom (g := g) cl (fun _ k => sub _ k) gen few no ha atom
  obtain ⟨G,flow⟩ := gate_with_flow sub hp h f
  exact inf (count_forced atom (sub _ ha) (end_budget sq r) om sub
    (G.all_steps g flow sub cl sub gen))

theorem closure_of_three_finite (h : FiniteCofinal D)
    (g : Good D) (om : Omega (End (End (End D))))
    (cl : Closed Cpo.zero B) (sub : ∀ x ∈ B, Compact x)
    (gen : Generated Cpo.zero B) : B.Finite := by
  by_contra inf
  obtain ⟨sq⟩ := has_square g sub gen inf
  have b := omega_down om
  have g₁ := good_of_iterates (omega_down b) b om
  have sp : Sparse g.basis := by
    intro d L hd
    exact sparse g (approxAt_retract (Retract.refl D) g₁.alg g₁.fin) hd
  obtain ⟨c,A,s,n⟩ := terminal_stage (g := g) h sp cl sub gen inf
  exact prime_needed sq (Cone.retract (show Compact c from s.sub s.cl.base)) om
    (Cone.closed s.cl) (fun _ k => Cone.compact (s.sub k)) (Cone.generated s.cl s.gen)
    (Cone.infinite s.cl s.inf) (Cone.no_prime s.cl n)

theorem third_finite_cofinal (h : FiniteCofinal D)
    (om : Omega (End (End (End D)))) : SB D := by
  have a := omega_down om
  have b := omega_down a
  have c := omega_down b
  have g := good_of_iterates c b a
  exact ⟨c,bifinite_of_closed g (locally_of_finite g fun _ => closure_of_three_finite h g om)⟩

theorem three_iterates (om : Omega (End (End (End D)))) : SB D := by
  by_cases h : FiniteCofinal D
  · exact third_finite_cofinal h om
  exact (third_no_finite_cofinal h).mp om

theorem third_iff : Omega (End (End (End D))) ↔ SB D :=
  ⟨three_iterates,third_of_sb⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.Containment -/
noncomputable section
/-! Recovering the stable order on arbitrary internal exponentials
and applying the intrinsic theorem up to order isomorphism. -/
universe u
namespace StableBifiniteness
variable {m : Convention} {C : ClassOf.{u}} {A B Z : Obj.{u}}

namespace FullCCC
variable (h : FullCCC m C)
include h

theorem all_maps (a : C A) (b : C B) (f : A ⇒ₛ B) : Allowed m f := by
  intro e
  subst m
  exact h.internal.all a b f

theorem from_product (a : C A) (b : C B) (z : C Z) (f : A × B ⇒ₛ Z) : Allowed m f := by
  obtain ⟨t⟩ := h.2
  let P := t.products.prod a b
  let e := P.iso (h.1 _ P.mem).1
  have r := (h.all_maps P.mem z (f.comp (isoHom e))).comp (allowed_iso e.symm)
  have eq : (f.comp (isoHom e)).comp (isoHom e.symm) = f :=
    Hom.ext fun x => congrArg f.val (e.apply_symm_apply x)
  exact eq ▸ r

theorem compare (a : C A) (E : Exponential m C A A) (x y : E.obj) :
    E.read x ≤ E.read y ↔ x ≤ y := by
  refine ⟨fun xy => ?_,fun e => E.read.mono e⟩
  by_cases ne : ∃ d : A, Compact d ∧ ¬ d ≤ Cpo.zero
  · obtain ⟨d,k,n⟩ := ne
    let g := threshold k xy
    let f := Hom.uncurry g
    obtain ⟨t,⟨_,q⟩,_⟩ := E.transpose a f (h.from_product a a a f)
    have et : ∀ v, E.read (t v) = g v := fun v => Hom.ext fun w => q v w
    have ex : t Cpo.zero = x := E.ext a ((et _).trans (low k xy n))
    have ey : t d = y := E.ext a ((et _).trans (high k xy le_rfl))
    exact ex.ge.trans ((t.mono (Cpo.bot d)).trans ey.le)
  exact (E.ext a (Hom.ext fun w =>
    (compact_or_equal (h.1 _ a).1 (E.read x w) (E.read y w)).resolve_left ne)).le

theorem endomorphism (a : C A) : ∃ E, C E ∧ Nonempty (E ≃o End A) := by
  obtain ⟨e⟩ := h.internal.exp A A a a
  exact ⟨e.obj,e.mem,⟨orderIso e.read.val
    (fun f => e.point a f (h.all_maps a a f)) (h.compare a e)⟩⟩

end FullCCC

def Realized (C : ClassOf.{u}) (X : Type u) [PartialOrder X] :=
  ∃ A, C A ∧ Nonempty (A ≃o X)

namespace Realized
variable {X : Type u} [PartialOrder X] {C : ClassOf.{u}} {m : Convention}

theorem omega (r : Realized C X) (h : FullCCC m C) : Omega X := by
  obtain ⟨A,ca,⟨i⟩⟩ := r
  exact omega_iso i (h.1 A ca)

theorem next [Cpo X] (r : Realized C X) (h : FullCCC m C) : Realized C (End X) := by
  obtain ⟨A,ca,⟨i⟩⟩ := r
  obtain ⟨E,ce,⟨e⟩⟩ := h.endomorphism ca
  exact ⟨E,ce,⟨e.trans (endIso i)⟩⟩

end Realized

/-- Under either convention every object of a full CCC of ω-algebraic meet-cpos belongs to SB. -/
theorem FullCCC.contained (h : FullCCC m C) (a : C A) : SB A := by
  have s : Realized C A := ⟨A,a,⟨OrderIso.refl _⟩⟩
  exact three_iterates (((s.next h).next h).next h |>.omega h)

end StableBifiniteness

end

/-! ## StableBifiniteness.Largest -/
noncomputable section
/-!
The Amadio–Curien problem (Domains and Lambda-Calculi, section 12.4,
immediately after Exercise 12.4.11). The two conventions are explicit.
The order on classes is inclusion on objects, since the categories are full.
-/
universe u
namespace StableBifiniteness
open Set

def StableObjects : ClassOf.{u} := fun X => SB X

def one : Obj.{u} := by
  let : PartialOrder PUnit.{u+1} := {
    le := fun _ _ => True
    lt := fun _ _ => True ∧ ¬ True
    le_refl := fun _ => trivial
    le_trans := fun _ _ _ _ _ => trivial
    le_antisymm := fun _ _ _ _ => Subsingleton.elim _ _ }
  let : Finite PUnit.{u+1} := Finite.of_injective (fun _ => false)
    (fun _ _ _ => Subsingleton.elim _ _)
  let : Cpo PUnit.{u+1} := finiteDomain PUnit.unit (fun _ => trivial)
    ⟨fun x _ => x,fun _ _ => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩⟩
  exact bundle PUnit.{u+1}

theorem SB.allowed {X Y : Type u} [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y]
    (a : SB X) (b : SB Y) (f : X ⇒ₛ Y) (m : Convention) : Allowed m f :=
  fun _ => least_of_dcc a.1.1 b.1.1 (dcc_of_finitary a.family.finitary) f

variable (m : Convention) {A B : Obj.{u}}

def standardProducts : Products m StableObjects.{u} where
  prod := by
    intro A B a b
    let s := SB.prod a b
    refine ⟨bundle (A × B),s,Hom.fst,Hom.snd,allowed_fst,allowed_snd,?_⟩
    intro Z z f g _ _
    refine ⟨f.pair g,⟨SB.allowed z s _ m,fun _ => ⟨rfl,rfl⟩⟩,?_⟩
    rintro h ⟨_,r⟩
    exact Hom.ext fun i => Prod.ext (r i).1 (r i).2

def standardExponentials (a : StableObjects A) (b : StableObjects B) :
    ExponentialOf (standardProducts m) a b := by
  let e := SB.arrow a b
  refine ⟨bundle (A ⇒ₛ B),e,Hom.eval,SB.allowed (SB.prod e a) b _ m,?_⟩
  intro Z z f _
  let F : Z × A ⇒ₛ B := f
  refine ⟨Hom.curry F,⟨SB.allowed z e _ m,?_⟩,?_⟩
  · intro v w l r
    have eq : (w : (A ⇒ₛ B) × A) = (Hom.curry F v.1,v.2) := Prod.ext l r
    change Hom.eval (w : (A ⇒ₛ B) × A) = F v
    rw [eq]
    rfl
  rintro g ⟨_,rel⟩
  apply Hom.ext
  intro v
  exact Hom.ext fun x => rel (v,x) (g v,x) rfl rfl

/-- The countably based class is itself a full cartesian closed subcategory. -/
theorem stable_ccc : FullCCC m StableObjects.{u} := by
  have one_sb : StableObjects one.{u} := by
    let : Finite one.{u} := Finite.of_injective (fun _ => false)
      (fun _ _ _ => show ( _ : PUnit.{u+1}) = _ from Subsingleton.elim _ _)
    exact finite_sb _
  refine ⟨fun _ s => s.1,⟨⟨⟨one,one_sb,?_⟩,standardProducts m,
    fun {_ _} a b => standardExponentials m a b⟩⟩⟩
  intro Z _
  refine ⟨Hom.const Z (Cpo.zero : one),allowed_const _,?_⟩
  intro f _
  exact Hom.ext fun x => (@Subsingleton.elim PUnit.{u+1} _ (f x) (Cpo.zero : one))

/-- Largest among all full cartesian closed subcategories of the
omega-algebraic pointed meet cpos, not assumed replete. -/
theorem amadio_curien :
    IsGreatest {C : ClassOf.{u} | FullCCC m C} StableObjects := by
  refine ⟨stable_ccc m,?_⟩
  intro C h X a
  exact FullCCC.contained h a

end StableBifiniteness

end

/-! ## StableBifiniteness.MathlibCategory -/
noncomputable section
/-! A bridge to Mathlib's ordinary categorical API.
A full subcategory keeps every map admitted by the selected convention.
A cartesian closed structure is a CartesianMonoidalCategory with a
MonoidalClosed structure for the very same tensor. -/
universe u v
namespace StableBifiniteness
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

structure Member (m : Convention) (C : ClassOf.{u}) where
  space : Obj.{u}
  mem : C space

namespace Member
variable {m : Convention} {C : ClassOf.{u}} {A B Z : Member m C}

abbrev Maps (A B : Member m C) := {f : A.space ⇒ₛ B.space // Allowed m f}

instance : Category.{u} (Member m C) where
  Hom := Maps
  id _ := ⟨Hom.ident _,allowed_id⟩
  comp f g := ⟨g.val.comp f.val,g.property.comp f.property⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def arrow (f : A.space ⇒ₛ B.space) (hf : Allowed m f) : A ⟶ B := ⟨f,hf⟩

abbrev map (f : A ⟶ B) : A.space ⇒ₛ B.space := (show Maps A B from f).val

theorem valid (f : A ⟶ B) : Allowed m (map f) := (show Maps A B from f).property

theorem ext {f g : A ⟶ B} (h : ∀ x, map f x = map g x) : f = g :=
  Subtype.ext (Hom.ext h)

theorem eq_at {f g : A ⟶ B} (e : f = g) (x : A.space) : map f x = map g x :=
  congrArg (fun v => map v x) e

theorem comp_apply (f : A ⟶ B) (g : B ⟶ Z) (x : A.space) :
    map (f ≫ g) x = map g (map f x) := rfl

def inclusion (m : Convention) (C : ClassOf.{u}) : Member m C ⥤ Member m (fun _ => True) where
  obj X := ⟨X.space,trivial⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def inclusionFull (m : Convention) (C : ClassOf.{u}) : (inclusion m C).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

end Member

/-- The library definition of the class under comparison. -/
def MathlibCCC (m : Convention) (C : ClassOf.{u}) : Prop :=
  (∀ X, C X → Omega X) ∧
    ∃ t : CartesianMonoidalCategory (Member m C),
      Nonempty (@MonoidalClosed (Member m C) _ t.toMonoidalCategory)

section RightAdjoint
variable {K : Type u} [Category.{v} K]

/-- Representability, with naturality in the source obtained by uniqueness. -/
def rightAdjoint {F : K ⥤ K} (E : K → K) (eval : ∀ Y, F.obj (E Y) ⟶ Y)
    (uniq : ∀ X Y (f : F.obj X ⟶ Y), ∃! g : X ⟶ E Y, F.map g ≫ eval Y = f) :
    Σ G : K ⥤ K, F ⊣ G := by
  let k := fun X Y (g : X ⟶ E Y) => F.map g ≫ eval Y
  have bij : ∀ X Y, Function.Bijective (k X Y) := by
    intro X Y
    constructor
    · intro f g e
      exact (uniq X Y (k X Y g)).unique e rfl
    intro f
    exact (uniq _ _ f).exists
  let e := fun X Y => (Equiv.ofBijective (k X Y) (bij X Y)).symm
  have nat : ∀ X' X Y (f : X' ⟶ X) (g : F.obj X ⟶ Y),
      e X' Y (F.map f ≫ g) = f ≫ e X Y g := by
    intro X' X Y f g
    apply (e X' Y).symm.injective
    rw [Equiv.symm_apply_apply]
    change F.map f ≫ g = F.map (f ≫ e X Y g) ≫ eval Y
    rw [F.map_comp,Category.assoc]
    exact congrArg (fun z => F.map f ≫ z) ((e X Y).symm_apply_apply g).symm
  exact ⟨_,Adjunction.adjunctionOfEquivRight (F := F) (G_obj := E) e nat⟩
end RightAdjoint

end StableBifiniteness

end

/-! ## StableBifiniteness.FromMathlib -/
noncomputable section
/-! From arbitrary Mathlib cartesian closed data to the pointwise
universal properties. Products are written in reverse order to match
Mathlib's left tensoring convention. -/
universe u
namespace StableBifiniteness
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace Member
variable {m : Convention} {C : ClassOf.{u}}

abbrev ofMem (m : Convention) {A : Obj.{u}} (a : C A) : Member m C := ⟨A,a⟩

section
variable (m : Convention) (C : ClassOf.{u}) [CartesianMonoidalCategory (Member m C)]

def chosenProducts : Products m C where
  prod := by
    intro A B a b
    let X := ofMem m a
    let Y := ofMem m b
    refine ⟨(Y ⊗ X).space,(Y ⊗ X).mem,map (snd Y X),map (fst Y X),
      valid _,valid _,?_⟩
    intro Z z f g hf hg
    let U := ofMem m z
    let i : U ⟶ X := arrow f hf
    let j : U ⟶ Y := arrow g hg
    let t := lift j i
    refine ⟨map t,⟨valid t,fun w => ⟨eq_at (lift_snd j i) w,eq_at (lift_fst j i) w⟩⟩,?_⟩
    rintro v ⟨hv,l⟩
    let r : U ⟶ Y ⊗ X := arrow v hv
    have e : r = t := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (Member.ext (fun w => (l w).2) : r ≫ fst Y X = j).trans (lift_fst j i).symm
      exact (Member.ext (fun w => (l w).1) : r ≫ snd Y X = i).trans (lift_snd j i).symm
    exact Hom.ext (eq_at e)

end

section
variable [CartesianMonoidalCategory (Member m C)] [MonoidalClosed (Member m C)]
    {A B Z : Member m C}

theorem transposes_iff (f : A ⊗ Z ⟶ B) (g : Z ⟶ (ihom A).obj B) :
    Transposes ((chosenProducts m C).prod ((ihom A).obj B).mem A.mem)
      ((chosenProducts m C).prod Z.mem A.mem) (map ((ihom.ev A).app B)) (map f) (map g) ↔
      MonoidalClosed.uncurry g = f := by
  let Q := (chosenProducts m C).prod Z.mem A.mem
  let P := (chosenProducts m C).prod ((ihom A).obj B).mem A.mem
  have l : ∀ v, P.fst (map (A ◁ g) v) = map g (Q.fst v) :=
    fun v => eq_at (whiskerLeft_snd A g) v
  have r : ∀ v, P.snd (map (A ◁ g) v) = Q.snd v :=
    fun v => eq_at (whiskerLeft_fst A g) v
  constructor
  · intro h
    rw [MonoidalClosed.uncurry_eq]
    exact Member.ext fun v => h v _ (l v) (r v)
  intro e v w a b
  have u : w = map (A ◁ g) v := P.inj (a.trans (l v).symm) (b.trans (r v).symm)
  rw [u]
  rw [MonoidalClosed.uncurry_eq] at e
  exact eq_at e v

def chosenExponentials {A B : Obj.{u}} (a : C A) (b : C B) :
    ExponentialOf (chosenProducts m C) a b := by
  let X := ofMem m a
  let Y := ofMem m b
  let E := (ihom X).obj Y
  let ev := (ihom.ev X).app Y
  refine ⟨E.space,E.mem,map ev,valid ev,?_⟩
  intro Z z f hf
  let U := ofMem m z
  let t : X ⊗ U ⟶ Y := arrow f hf
  let g := MonoidalClosed.curry t
  refine ⟨map g,⟨valid g,(transposes_iff t g).mpr (MonoidalClosed.uncurry_curry _)⟩,?_⟩
  rintro h ⟨ah,p⟩
  let k : U ⟶ E := arrow h ah
  have q : k = g := (MonoidalClosed.eq_curry_iff t k).mpr ((transposes_iff t k).mp p)
  exact Hom.ext (eq_at q)

def extract (m : Convention) (C : ClassOf.{u}) [CartesianMonoidalCategory (Member m C)]
    [MonoidalClosed (Member m C)] : CCCData m C where
  terminal := by
    let T := 𝟙_ (Member m C)
    refine ⟨T.space,T.mem,?_⟩
    intro Z z
    let X := ofMem m z
    refine ⟨map (toUnit X),valid (toUnit X),?_⟩
    intro f hf
    let t : X ⟶ T := arrow f hf
    exact Hom.ext (eq_at (toUnit_unique t (toUnit X)))
  products := chosenProducts m C
  exponentials := fun {_ _} a b => chosenExponentials a b
end
end Member

theorem MathlibCCC.universal {m : Convention} {C : ClassOf.{u}} (h : MathlibCCC m C) :
    FullCCC m C := by
  obtain ⟨om,t,⟨s⟩⟩ := h
  let := t
  let := s
  exact ⟨om,⟨Member.extract m C⟩⟩

end StableBifiniteness

end

/-! ## StableBifiniteness.ToMathlib -/
noncomputable section
/-! Reverse bridge. Chosen universal properties yield actual product
cones, a cartesian monoidal structure and a right adjoint to each tensor. -/
universe u
namespace StableBifiniteness
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits
namespace Member
variable {m : Convention} {C : ClassOf.{u}}

def terminalCone (s : CCCData m C) : LimitCone (Functor.empty.{0} (Member m C)) := by
  let T := ofMem m s.terminal.choose_spec.1
  have u : ∀ {Z}, C Z → ∃! f : Z ⇒ₛ T.space, Allowed m f := s.terminal.choose_spec.2
  let f : ∀ X : Member m C, X ⟶ T := fun X =>
    arrow (u X.mem).exists.choose (u X.mem).exists.choose_spec
  refine ⟨asEmptyCone T,IsTerminal.ofUniqueHom f ?_⟩
  intro X g
  exact Member.ext (fun x => congrArg (fun k : X.space ⇒ₛ T.space => k x)
    ((u X.mem).unique (valid g) (valid (f X))))

def productCone (P : Products m C) (X Y : Member m C) : LimitCone (pair X Y) := by
  let t := P.prod Y.mem X.mem
  let W := ofMem m t.mem
  let a : W ⟶ X := arrow t.snd t.right
  let b : W ⟶ Y := arrow t.fst t.left
  have unique := fun s : BinaryFan X Y =>
    t.pair s.pt.mem (map s.snd) (map s.fst) (valid s.snd) (valid s.fst)
  let r := fun s : BinaryFan X Y =>
    (arrow (A := s.pt) (B := W) (unique s).exists.choose (unique s).exists.choose_spec.1)
  have fac : ∀ s v, t.fst (map (r s) v) = map s.snd v ∧ t.snd (map (r s) v) = map s.fst v :=
    fun s => (unique s).exists.choose_spec.2
  refine ⟨BinaryFan.mk a b,BinaryFan.isLimitMk r (fun s => Member.ext (fun v => (fac s v).2))
    (fun s => Member.ext (fun v => (fac s v).1)) ?_⟩
  intro s f l h
  exact Member.ext fun v => t.inj ((eq_at h v).trans (fac s v).1.symm)
    ((eq_at l v).trans (fac s v).2.symm)

abbrev cartesian (s : CCCData m C) : CartesianMonoidalCategory (Member m C) :=
  ofChosenFiniteProducts (terminalCone s) (productCone s.products)

abbrev target (s : CCCData m C) (X Y : Member m C) :=
  ofMem m (s.exponentials X.mem Y.mem).mem

@[implicit_reducible]
def closed (s : CCCData m C) :
    @MonoidalClosed (Member m C) _ (cartesian s).toMonoidalCategory := by
  let := cartesian s
  refine ⟨fun X => ?_⟩
  let F := tensorLeft X
  let R := target s X
  let eval : ∀ Y, F.obj (R Y) ⟶ Y := fun Y =>
    arrow (s.exponentials X.mem Y.mem).ev (s.exponentials X.mem Y.mem).allowed
  have uniq : ∀ Z Y (f : F.obj Z ⟶ Y), ∃! g : Z ⟶ R Y, F.map g ≫ eval Y = f := by
    intro Z Y f
    let e := s.exponentials X.mem Y.mem
    let P := s.products.prod e.mem X.mem
    let Q := s.products.prod Z.mem X.mem
    have l : ∀ (g : Z ⟶ R Y) v, P.fst (map (F.map g) v) = map g (Q.fst v) :=
      fun g v => eq_at (whiskerLeft_snd X g) v
    have r : ∀ (g : Z ⟶ R Y) v, P.snd (map (F.map g) v) = Q.snd v :=
      fun g v => eq_at (whiskerLeft_fst X g) v
    obtain ⟨k,⟨hk,rel⟩,u⟩ := e.universal Z.mem (map f) (valid f)
    let g : Z ⟶ R Y := arrow k hk
    refine ⟨g,Member.ext (fun v => rel v _ (l g v) (r g v)),?_⟩
    intro t h
    have law : Transposes P Q e.ev (map f) (map t) := by
      intro v w a b
      have eq : w = map (F.map t) v := P.inj (a.trans (l t v).symm) (b.trans (r t v).symm)
      rw [eq]
      exact eq_at h v
    exact Member.ext fun v => congrArg (fun z : Z.space ⇒ₛ e.obj => z v)
      (u (map t) ⟨valid t,law⟩)
  let adj := rightAdjoint (F := F) R eval uniq
  exact ⟨adj.1,adj.2⟩
end Member

theorem mathlib_iff {m : Convention} {C : ClassOf.{u}} :
    MathlibCCC m C ↔ FullCCC m C := by
  refine ⟨MathlibCCC.universal,?_⟩
  rintro ⟨om,⟨s⟩⟩
  exact ⟨om,Member.cartesian s,⟨Member.closed s⟩⟩

/-- The problem stated with Mathlib's categories, finite product cones
and adjunctions. The comparison class contains all choices of the tensor. -/
theorem amadio_curien_mathlib (m : Convention) :
    IsGreatest {C : ClassOf.{u} | MathlibCCC m C} StableObjects := by
  have e : {C : ClassOf.{u} | MathlibCCC m C} = {C | FullCCC m C} :=
    Set.ext fun _ => mathlib_iff
  rw [e]
  exact amadio_curien m

end StableBifiniteness

end

/-! ## OneStep.Geometry -/
noncomputable section
/-!
Two alternating anchors. Points 0 and 1 are the anchors, point n+2
is the nth moving point. Line n covers points n%2, n+2 and n+3.
-/
universe u
namespace StableBifiniteness.OneStep
open Set

inductive Ladder : Type u where
  | base
  | pt : ℕ → Ladder
  | line : ℕ → Ladder
  deriving DecidableEq

open Ladder
def Inc (i n : ℕ) : Prop := i = n % 2 ∨ i = n + 2 ∨ i = n + 3

def le : Ladder.{u} → Ladder.{u} → Prop
  | base,_ => True
  | pt i,pt j => i = j
  | pt i,line n => Inc i n
  | line m,line n => m = n
  | _,_ => False

instance : PartialOrder Ladder.{u} where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [le] <;> (intros; subst_vars; first | rfl | assumption)
  le_antisymm x y := by cases x <;> cases y <;> simp [le] <;> exact fun h _ => h

instance : Countable Ladder.{u} := by
  let code : Ladder.{u} → ℕ
    | base => 0
    | pt i => 2*i+1
    | line n => 2*n+2
  apply Function.Injective.countable (f := code)
  intro x y
  cases x <;> cases y <;> simp [code] <;> omega

variable {x y z w t : Ladder.{u}} {i j k m n : ℕ}

theorem bottom (x : Ladder.{u}) : base ≤ x := by cases x <;> exact True.intro
theorem below_base (h : x ≤ base) : x = base := by cases x <;> first | rfl | exact False.elim h
theorem above_line (h : line n ≤ x) : line n = x := by
  cases x with
  | base | pt => exact False.elim h
  | line m => exact congrArg line (show n = m from h)
theorem dots (h : (pt i : Ladder.{u}) ≤ pt j) : i = j := h
theorem on_line : (pt i : Ladder.{u}) ≤ line n ↔ Inc i n := Iff.rfl

theorem anchor_le (n : ℕ) : (pt (n%2) : Ladder.{u}) ≤ line n := Or.inl rfl
theorem here_le (n : ℕ) : (pt (n+2) : Ladder.{u}) ≤ line n := Or.inr (Or.inl rfl)
theorem next_le (n : ℕ) : (pt (n+3) : Ladder.{u}) ≤ line n := Or.inr (Or.inr rfl)

theorem unique_line (a : Inc i n) (b : Inc j n) (c : Inc i m) (d : Inc j m)
    (ne : i ≠ j) : n = m := by
  unfold Inc at *
  omega

theorem only_third (a : Inc i n) (b : Inc j n) (c : Inc k n) (d : Inc m n)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (im : i ≠ m) (jm : j ≠ m) : k = m := by
  unfold Inc at *
  omega

theorem upper_line (ij : i ≠ j) (a : pt i ≤ w) (b : pt j ≤ w) :
    ∃ n, w = line n ∧ Inc i n ∧ Inc j n := by
  cases w with
  | base => exact False.elim a
  | pt => exact (ij ((dots a).trans (dots b).symm)).elim
  | line n => exact ⟨n,rfl,a,b⟩

theorem unique_bound (xy : ¬ x ≤ y) (yx : ¬ y ≤ x)
    (xw : x ≤ w) (yw : y ≤ w) (xt : x ≤ t) (yt : y ≤ t) : w = t := by
  cases x with
  | base => exact (xy (bottom _)).elim
  | line i => exact (yx (yw.trans (above_line xw).ge)).elim
  | pt i =>
    cases y with
    | base => exact (yx (bottom _)).elim
    | line j => exact (xy (xw.trans (above_line yw).ge)).elim
    | pt j =>
      have ne : i ≠ j := fun e => xy e
      obtain ⟨n,rfl,a,b⟩ := upper_line ne xw yw
      obtain ⟨m,rfl,c,d⟩ := upper_line ne xt yt
      exact congrArg line (unique_line a b c d ne)

theorem unique_last (xy : ¬ x ≤ y) (yx : ¬ y ≤ x)
    (xz : ¬ x ≤ z) (zx : ¬ z ≤ x) (yz : ¬ y ≤ z) (zy : ¬ z ≤ y)
    (xt : ¬ x ≤ t) (tx : ¬ t ≤ x) (yt : ¬ y ≤ t) (ty : ¬ t ≤ y)
    (a : x ≤ w) (b : y ≤ w) (c : z ≤ w) (d : t ≤ w) : z = t := by
  have point {p q : Ladder.{u}} (pq : ¬ p ≤ q) (qp : ¬ q ≤ p)
      (pw : p ≤ w) (qw : q ≤ w) : ∃ i, p = pt i := by
    cases p with
    | base => exact (pq (bottom _)).elim
    | line => exact (qp (qw.trans (above_line pw).ge)).elim
    | pt i => exact ⟨i,rfl⟩
  obtain ⟨i,rfl⟩ := point xy yx a b
  obtain ⟨j,rfl⟩ := point yx xy b a
  obtain ⟨k,rfl⟩ := point zx xz c a
  obtain ⟨l,rfl⟩ := point tx xt d a
  obtain ⟨n,rfl,h,g⟩ := upper_line (show i ≠ j from xy) a b
  exact congrArg pt (only_third h g c d xy xz yz xt yt)

theorem step_mub (n : ℕ) : Mub (pt (n%2) : Ladder.{u}) (pt (n+2)) (line n) := by
  refine ⟨anchor_le n,here_le n,?_⟩
  intro t a b _
  exact (unique_bound (show ¬ (pt (n%2) : Ladder.{u}) ≤ pt (n+2) from
    fun e => (show n%2 ≠ n+2 by omega) e)
    (fun e => (show n+2 ≠ n%2 by omega) e) (anchor_le n) (here_le n) a b).le

end StableBifiniteness.OneStep

end

/-! ## OneStep.Domain -/
noncomputable section
/-! The countable height-two order is a meet-cpo in which all elements are compact. -/
universe u
namespace StableBifiniteness.OneStep
open Ladder Set
variable {x y z w t : Ladder.{u}} {i j n : ℕ} {S : Set Ladder.{u}}

theorem below_point (h : x ≤ pt i) : x = base ∨ x = pt i := by
  cases x with
  | base => exact Or.inl rfl
  | pt j => exact Or.inr (congrArg pt (dots h))
  | line => exact False.elim h

theorem lower_trivial (a : x ≤ w) (b : y ≤ w)
    (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (l : z ≤ x) (r : z ≤ y) : z = base := by
  cases x with
  | base => exact below_base l
  | line => exact (yx (b.trans (above_line a).ge)).elim
  | pt i => exact (below_point l).resolve_right (fun e => xy (e.ge.trans r))

open Classical in
def meet (x y : Ladder.{u}) : Ladder.{u} :=
  if x ≤ y then x else if y ≤ x then y else base

theorem meet_iff (a : x ≤ w) (b : y ≤ w) :
    z ≤ meet x y ↔ z ≤ x ∧ z ≤ y := by
  unfold meet
  split
  · next h => exact ⟨fun l => ⟨l,l.trans h⟩, And.left⟩
  split
  · next h => exact ⟨fun l => ⟨l.trans h,l⟩, And.right⟩
  next hn hm =>
    refine ⟨fun l => ⟨l.trans (bottom _),l.trans (bottom _)⟩,?_⟩
    exact fun h => (lower_trivial a b hn hm h.1 h.2).le

theorem greatest (d : Asc S) : ∃ x, IsGreatest S x := by
  by_cases h : ∃ n, line n ∈ S
  · obtain ⟨n,k⟩ := h
    refine ⟨line n,k,?_⟩
    intro y hy
    obtain ⟨w,_,l,r⟩ := d.up hy k
    exact l.trans (above_line r).ge
  by_cases a : ∃ i, pt i ∈ S
  · obtain ⟨i,k⟩ := a
    refine ⟨pt i,k,?_⟩
    intro y hy
    obtain ⟨w,hw,l,r⟩ := d.up hy k
    cases w with
    | base => exact False.elim r
    | line n => exact (h ⟨n,hw⟩).elim
    | pt j => exact l.trans (congrArg pt (dots r)).ge
  have all : ∀ x ∈ S, x = base := by
    intro x hx
    cases x with
    | base => rfl
    | line n => exact (h ⟨n,hx⟩).elim
    | pt i => exact (a ⟨i,hx⟩).elim
  obtain ⟨x,hx⟩ := d.ne
  exact ⟨x,hx,fun y hy => (all _ hy).le.trans (bottom x)⟩

theorem attained (d : Asc S) (l : IsLUB S x) : x ∈ S := by
  obtain ⟨y,h,k⟩ := greatest d
  exact (le_antisymm (l.1 h) (l.2 k)) ▸ h

instance meetCpo : Cpo Ladder.{u} where
  m := ⟨meet,fun h k => meet_iff h k⟩
  zero := base
  bot := bottom
  complete := by
    intro S d
    obtain ⟨x,h,k⟩ := greatest d
    exact ⟨x,k,fun _ l => l h⟩
  continuous := by
    intro s x y w t d l _ _ ub
    exact ub _ (attained d l)

theorem all_compact (x : Ladder.{u}) : Compact x :=
  fun _ _ d l h => ⟨_,attained d l,h⟩

theorem omega_ladder : Omega Ladder.{u} := by
  refine ⟨?_, Set.to_countable _⟩
  intro x
  have hx : x ∈ Appr x := ⟨all_compact _,le_rfl⟩
  exact ⟨⟨⟨x,hx⟩,fun _ _ h k => ⟨x,hx,h.2,k.2⟩⟩,fun _ h => h.2,fun _ h => h hx⟩

theorem finite_ideal : Finitary Ladder.{u} := by
  classical
  intro x _
  cases x with
  | base =>
    exact (Set.finite_singleton base).subset fun _ e => below_base e
  | pt i =>
    exact ((Set.finite_singleton (pt i)).insert base).subset fun _ e => below_point e
  | line n =>
    let S : Set Ladder.{u} := {base,pt (n%2),pt (n+2),pt (n+3),line n}
    have fin : S.Finite := by dsimp [S]; exact ((((Set.finite_singleton _).insert _).insert _).insert _).insert _
    refine fin.subset ?_
    intro y h
    cases y with
    | base => exact Or.inl rfl
    | line m => exact Or.inr (Or.inr (Or.inr (Or.inr (above_line h))))
    | pt i =>
      rcases (show Inc i n from h) with e|e|e
      · exact Or.inr (Or.inl (congrArg pt e))
      · exact Or.inr (Or.inr (Or.inl (congrArg pt e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg pt e))))

theorem all_least (f : End Ladder.{u}) : LeastInputs f.val :=
  least_of_dcc omega_ladder.1 omega_ladder.1 (dcc_of_finitary finite_ideal) f

/-- Distinct points on the same line meet at the bottom. -/
theorem separated (f : End Ladder.{u}) (li : Inc i n) (lj : Inc j n) (ij : i ≠ j)
    (l : z ≤ f (pt i)) (r : z ≤ f (pt j)) : z ≤ f base := by
  have h : z ≤ f (pt i ⊓ₛ pt j) := f.stable (on_line.mpr li) (on_line.mpr lj) l r
  have eq : (pt i : Ladder.{u}) ⊓ₛ pt j = base :=
    lower_trivial (on_line.mpr li) (on_line.mpr lj) ij (Ne.symm ij)
      (Cpo.m.l (on_line.mpr li) (on_line.mpr lj)) (Cpo.m.r (on_line.mpr li) (on_line.mpr lj))
  exact eq ▸ h

end StableBifiniteness.OneStep

end

/-! ## OneStep.Restriction -/
noncomputable section
/-! A convenient form of the stable restriction equations on the ladder. -/
universe u
namespace StableBifiniteness.OneStep
open Ladder
variable {f : End Ladder.{u}} {g : Ladder.{u} → Ladder.{u}} {i j n : ℕ}

def Respects (f : End Ladder.{u}) (g : Ladder.{u} → Ladder.{u}) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → ∀ z, z ≤ g x ↔ z ≤ g y ∧ z ≤ f x

theorem Respects.lower (h : Respects f g) (x : Ladder.{u}) : g x ≤ f x :=
  ((h (le_refl x) (g x)).mp le_rfl).2

theorem Respects.mono (h : Respects f g) : Monotone g :=
  fun x _ xy => ((h xy (g x)).mp le_rfl).1

def Respects.hom (h : Respects f g) : End Ladder.{u} where
  val := g
  mono := h.mono
  cont := by
    intro S x y d l ub
    exact ub x (attained d l)
  stable := by
    intro x y w z a b l r
    have t : x ⊓ₛ y ≤ w := (Cpo.m.l a b).trans a
    exact (h t z).mpr ⟨l.trans (h.mono a),f.stable a b
      (l.trans (h.lower x)) (r.trans (h.lower y))⟩

theorem Respects.below (h : Respects f g) : h.hom ≤ f :=
  ⟨h.lower,fun _ _ _ e l r => (h e _).mpr ⟨l,r⟩⟩

def levels (b : Ladder.{u}) (P L : ℕ → Ladder.{u}) : Ladder.{u} → Ladder.{u}
  | base => b
  | pt i => P i
  | line n => L n

theorem levels_respect (P L : ℕ → Ladder.{u})
    (points : ∀ i, f base ≤ P i ∧ P i ≤ f (pt i))
    (lines : ∀ n, f base ≤ L n ∧ L n ≤ f (line n))
    (pairs : ∀ i n, Inc i n → ∀ z, z ≤ P i ↔ z ≤ L n ∧ z ≤ f (pt i)) :
    Respects f (levels (f base) P L) := by
  let a := levels (f base) P L
  have both (x) : f base ≤ a x ∧ a x ≤ f x := by
    cases x with
    | base => exact ⟨le_rfl,le_rfl⟩
    | pt i => exact points i
    | line n => exact lines n
  intro x y xy z
  by_cases e : x = y
  · subst y
    exact ⟨fun l => ⟨l,l.trans (both _).2⟩,And.left⟩
  cases x with
  | base => exact ⟨fun l => ⟨l.trans (both y).1,l⟩,And.right⟩
  | line => exact (e (above_line xy)).elim
  | pt i =>
    cases y with
    | base => exact False.elim xy
    | pt j => exact (e (congrArg pt (dots xy))).elim
    | line n => exact pairs i n xy z

theorem selected_point (a : Inc i n) (b : Inc j n)
    (k : Ladder.{u}) (yes : i = j → k = f (pt i))
    (no : i ≠ j → k = f base) (z : Ladder.{u}) :
    z ≤ k ↔ z ≤ f (pt j) ∧ z ≤ f (pt i) := by
  by_cases eq : i = j
  · rw [yes eq,eq]
    exact ⟨fun l => ⟨l,l⟩,And.left⟩
  rw [no eq]
  exact ⟨fun l => ⟨l.trans (f.mono (bottom _)),l.trans (f.mono (bottom _))⟩,
    fun t => separated f a b eq t.2 t.1⟩

end StableBifiniteness.OneStep

end

/-! ## OneStep.Cut -/
noncomputable section
/-! A failed pair at n permits a stable cut. The prefix retains all
lines before n, and the resulting tail consists only of the anchors. -/
universe u
namespace StableBifiniteness.OneStep
open Ladder Set
variable {f : End Ladder.{u}} {i j m n : ℕ}

def Active (f : End Ladder.{u}) (n : ℕ) :=
  f (pt (n%2)) ≠ f base ∧ f (pt (n+2)) ≠ f base

def Rigid (n : ℕ) (f : End Ladder.{u}) :=
  ∀ m, n ≤ m → Active f m

def Flat (n : ℕ) (f : End Ladder.{u}) :=
  ∀ m, n < m → f (pt (m+2)) = f base ∧ f (line m) = f (pt (m%2))

def start (f : End Ladder.{u}) (n i : ℕ) :=
  if i ≤ n+2 then f (pt i) else f base

def keep (f : End Ladder.{u}) (n m : ℕ) :=
  if m = n ∧ f (pt (n+2)) ≠ f base then n+2 else m%2

def rest (f : End Ladder.{u}) (n m : ℕ) :=
  if m < n then f (line m) else f (pt (keep f n m))

theorem kept (f : End Ladder.{u}) (n m) : Inc (keep f n m) m ∧ keep f n m ≤ n+2 := by
  unfold keep Inc
  split <;> constructor <;> omega

theorem discarded (bad : ¬ Active f n) (mn : n ≤ m) (a : Inc i m)
    (e : i ≠ keep f n m) : start f n i = f base := by
  unfold start
  split
  · next low =>
      unfold keep at e
      split at e
      · next q =>
          have eq : i = n%2 := by unfold Inc at a; omega
          rw [eq]
          exact by_contra fun h => bad ⟨h,q.2⟩
      · next q =>
          have eq : i = n+2 := by unfold Inc at a; omega
          have eq' : m = n := by unfold Inc at a; omega
          rw [eq]
          exact by_contra fun h => q ⟨eq',h⟩
  · rfl

theorem truncate_ok (bad : ¬ Active f n) :
    Respects f (levels (f base) (start f n) (rest f n)) := by
  apply levels_respect
  · intro i
    unfold start
    split
    · exact ⟨f.mono (bottom _),le_rfl⟩
    · exact ⟨le_rfl,f.mono (bottom _)⟩
  · intro m
    unfold rest
    split
    · exact ⟨f.mono (bottom _),le_rfl⟩
    · exact ⟨f.mono (bottom _),f.mono (on_line.mpr (kept f n m).1)⟩
  intro i m a z
  unfold rest
  split
  · next lt =>
      have li : i ≤ n+2 := by unfold Inc at a; omega
      rw [start,ite_eq_left li]
      exact ⟨fun e => ⟨e.trans (f.mono (on_line.mpr a)),e⟩,And.right⟩
  next h =>
    apply selected_point a (kept f n m).1
    · intro e
      exact ite_eq_left (e.le.trans (kept f n m).2)
    · exact discarded bad (le_of_not_gt h) a

def truncate (bad : ¬ Active f n) : End Ladder.{u} := (truncate_ok bad).hom

theorem truncate_below (bad : ¬ Active f n) : truncate bad ≤ f := (truncate_ok bad).below

theorem truncate_pt (bad : ¬ Active f n) (lt : i ≤ n+2) : truncate bad (pt i) = f (pt i) :=
  ite_eq_left lt

theorem truncate_line (bad : ¬ Active f n) (lt : m < n) : truncate bad (line m) = f (line m) :=
  ite_eq_left lt

theorem truncate_flat (bad : ¬ Active f n) : Flat n (truncate bad) := by
  intro m l
  constructor
  · exact ite_eq_right (show ¬ m+2 ≤ n+2 by omega)
  rw [truncate_pt bad (i := m%2) (by omega)]
  change rest f n m = _
  rw [rest,ite_eq_right (by omega),keep,ite_eq_right (fun h => (ne_of_gt l) h.1)]

end StableBifiniteness.OneStep

end

/-! ## OneStep.Detection -/
noncomputable section
/-! The eventual tail either has only anchor values or is determined
by three distinct points on each line. Finite detection in the Berry
ideal is weaker than detection among all maps. We prove both. -/
universe u
namespace StableBifiniteness.OneStep
open Ladder Set

def initial (n : ℕ) : Set Ladder.{u} :=
  insert base ((pt '' Iic (n+2)) ∪ (line '' Iic n))

theorem finite_initial (n : ℕ) : (initial.{u} n).Finite :=
  (((Set.finite_Iic _).image pt).union ((Set.finite_Iic _).image line)).insert _

def AgreeOn (n : ℕ) (f g : End Ladder.{u}) := ∀ x ∈ initial n, f x = g x

variable {n m i j : ℕ} {f g : End Ladder.{u}}

theorem AgreeOn.base_eq (h : AgreeOn n f g) : f base = g base := h _ (Or.inl rfl)

theorem AgreeOn.point (h : AgreeOn n f g) (a : i ≤ n+2) : f (pt i) = g (pt i) :=
  h _ (Or.inr (Or.inl ⟨_,a,rfl⟩))

theorem AgreeOn.anchor (h : AgreeOn n f g) (t : ℕ) : f (pt (t%2)) = g (pt (t%2)) :=
  h.point (by omega)

theorem AgreeOn.at_line (h : AgreeOn n f g) (a : m ≤ n) : f (line m) = g (line m) :=
  h _ (Or.inr (Or.inr ⟨_,a,rfl⟩))

theorem finite_detect (n : ℕ) (f : End Ladder.{u})
    (test : ∀ g ≤ f, AgreeOn n f g → f ≤ g) : Compact f := by
  apply compact_test (finite_initial n) (fun _ _ => all_compact _)
  intro g l e
  exact test g l (fun x h => le_antisymm (e _ h) (l.1 _))

theorem flat_le (a : Flat n f) (h : AgreeOn n f g) (x : Ladder.{u}) : f x ≤ g x := by
  cases x with
  | base => exact h.base_eq.le
  | pt i =>
    by_cases v : i ≤ n+2
    · exact (h.point v).le
    have eq : i = i-2+2 := by omega
    rw [eq,(a (i-2) (by omega)).1,h.base_eq]
    exact g.mono (bottom _)
  | line m =>
    by_cases v : m ≤ n
    · exact (h.at_line v).le
    rw [(a m (by omega)).2,h.anchor]
    exact g.mono (anchor_le _)

theorem flat_unique (a : Flat n f) (b : Flat n g) (h : AgreeOn n f g) : f = g :=
  Hom.ext fun x => le_antisymm (flat_le a h x)
    (flat_le b (fun y hy => (h y hy).symm) x)

theorem flat_compact (a : Flat n f) : Compact f :=
  finite_detect n f fun _ l h => Hom.below le_rfl l (flat_le a h)

theorem apart (a : Inc i m) (b : Inc j m) (ne : i ≠ j) (v : f (pt i) ≠ f base) :
    ¬ f (pt i) ≤ f (pt j) :=
  fun le => v (le_antisymm (separated f a b ne le_rfl le) (f.mono (bottom _)))

theorem front_ne (m : ℕ) : m%2 ≠ m+2 := by omega
theorem front_a (m : ℕ) : Inc (m%2) m := Or.inl rfl
theorem front_x (m : ℕ) : Inc (m+2) m := Or.inr (Or.inl rfl)
theorem front_y (m : ℕ) : Inc (m+3) m := Or.inr (Or.inr rfl)

theorem line_forced (a : Active f m) (l : f (pt (m%2)) = g (pt (m%2)))
    (r : f (pt (m+2)) = g (pt (m+2))) : f (line m) = g (line m) :=
  unique_bound (apart (front_a _) (front_x _) (front_ne _) a.1)
    (apart (front_x _) (front_a _) (front_ne _).symm a.2)
    (f.mono (anchor_le m)) (f.mono (here_le m))
    (l.le.trans (g.mono (anchor_le m))) (r.le.trans (g.mono (here_le m)))

theorem rigid_detect (a : Rigid n f) (h : AgreeOn n f g)
    (last : ∀ m, n ≤ m → f (pt (m+2)) = g (pt (m+2)) →
      f (line m) = g (line m) → f (pt (m+3)) = g (pt (m+3))) : f = g := by
  have pt_eq : ∀ m, n ≤ m → f (pt (m+2)) = g (pt (m+2)) := by
    intro m l
    induction m, l using Nat.le_induction with
    | base => exact h.point le_rfl
    | succ m mn ih =>
      exact last m mn ih (line_forced (a m mn) (h.anchor _) ih)
  apply Hom.ext
  intro x
  cases x with
  | base => exact h.base_eq
  | pt i =>
    by_cases v : i ≤ n+2
    · exact h.point v
    have e : i = i-2+2 := by omega
    rw [e]
    exact pt_eq _ (by omega)
  | line m =>
    rcases le_total m n with l|l
    · exact h.at_line l
    exact line_forced (a m l) (h.anchor _) (pt_eq m l)

theorem rigid_compact (a : Rigid n f) : Compact f := by
  apply finite_detect n f
  intro g l h
  exact (rigid_detect a h (fun m _ _ e => Hom.agree le_rfl l (next_le m) e)).le

theorem rigid_unique (a : Rigid n f) (b : Rigid n g) (h : AgreeOn n f g) : f = g := by
  apply rigid_detect a h
  intro m mn e eq
  have v : f (pt (m+3)) ≠ f base := (a (m+1) (by omega)).2
  have u : g (pt (m+3)) ≠ g base := (b (m+1) (by omega)).2
  have l := h.anchor m
  have xl := (a m mn).1
  have xr := (a m mn).2
  have yl := (b m mn).1
  have yr := (b m mn).2
  apply unique_last (apart (front_a m) (front_x m) (front_ne m) xl)
    (apart (front_x m) (front_a m) (front_ne m).symm xr)
    (apart (front_a m) (front_y m) (by omega) xl)
    (apart (front_y m) (front_a m) (by omega) v)
    (apart (front_x m) (front_y m) (by omega) xr)
    (apart (front_y m) (front_x m) (by omega) v)
    _ _ _ _ (f.mono (anchor_le m)) (f.mono (here_le m))
    (f.mono (next_le m)) ((g.mono (next_le m)).trans eq.ge)
  · rw [l]; exact apart (front_a m) (front_y m) (by omega) yl
  · rw [l]; exact apart (front_y m) (front_a m) (by omega) u
  · rw [e]; exact apart (front_x m) (front_y m) (by omega) yr
  · rw [e]; exact apart (front_y m) (front_x m) (by omega) u

end StableBifiniteness.OneStep

end

/-! ## OneStep.Count -/
noncomputable section
/-! The compact elements are exactly the maps with a flat or a rigid tail. -/
universe u
namespace StableBifiniteness.OneStep
open Ladder Set

variable {n m : ℕ} {f g h : End Ladder.{u}}

theorem match_prefix (bad : ¬ Active f m) (nm : n < m) :
    AgreeOn n (truncate bad) f := by
  intro x hx
  rcases hx with rfl | ⟨i,il,rfl⟩ | ⟨i,il,rfl⟩
  · rfl
  · exact truncate_pt bad (il.trans (by omega : n+2 ≤ m+2))
  · exact truncate_line bad (lt_of_le_of_lt il nm)

theorem flat_support (a : Flat n f) (x : Ladder.{u}) :
    ∃ y ∈ initial n, y ≤ x ∧ f y = f x := by
  cases x with
  | base => exact ⟨_,Or.inl rfl,le_rfl,rfl⟩
  | pt i =>
    by_cases l : i ≤ n+2
    · exact ⟨pt i,Or.inr (Or.inl ⟨i,l,rfl⟩),le_rfl,rfl⟩
    have e : i = i-2+2 := by omega
    exact ⟨base,Or.inl rfl,bottom _,by rw [e,(a _ (show n < i-2 by omega)).1]⟩
  | line m =>
    rcases le_or_gt m n with l|l
    · exact ⟨line m, Or.inr (Or.inr ⟨m,l,rfl⟩),le_rfl,rfl⟩
    exact ⟨pt (m%2),Or.inr (Or.inl ⟨m%2,show m%2 ≤ n+2 by omega,rfl⟩),
      anchor_le m,(a m l).2.symm⟩

theorem flat_covered (a : Flat n f) (k : f ≤ h) (l : g ≤ h) (v : AgreeOn n g h) : f ≤ g := by
  apply Hom.below k l
  intro x
  obtain ⟨y,b,e,t⟩ := flat_support a x
  exact t.ge.trans ((k.1 y).trans ((v y b).ge.trans (g.mono e)))

def Eventual (f : End Ladder.{u}) := (∃ n, Flat n f) ∨ ∃ n, Rigid n f

def BasisBelow (f : End Ladder.{u}) := {g | g ≤ f ∧ Eventual g}

theorem eventual_compact (v : Eventual f) : Compact f := by
  rcases v with ⟨n,a⟩|⟨n,a⟩
  · exact flat_compact a
  · exact rigid_compact a

theorem count_data (n : ℕ) (P : ℕ → End Ladder.{u} → Prop)
    (det : ∀ {x y}, P n x → P n y → AgreeOn n x y → x = y) :
    {x | P n x}.Countable := by
  let : Finite (initial.{u} n) := (finite_initial n).to_subtype
  let code := fun (x : {x | P n x}) (y : initial.{u} n) => x.val y.val
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := code)
  intro a b h
  exact Subtype.ext (det a.property b.property (fun y p => congrFun h ⟨y,p⟩))

theorem count_eventual : {f : End Ladder.{u} | Eventual f}.Countable := by
  let A : ℕ → Set (End Ladder.{u}) := fun n => {f | Flat n f}
  let B : ℕ → Set (End Ladder.{u}) := fun n => {f | Rigid n f}
  have a : (⋃ n, A n).Countable := Set.countable_iUnion fun n => count_data n Flat flat_unique
  have b : (⋃ n, B n).Countable := Set.countable_iUnion fun n => count_data n Rigid rigid_unique
  apply (a.union b).mono
  rintro f (⟨n,e⟩|⟨n,e⟩)
  · exact Or.inl (Set.mem_iUnion.mpr ⟨n,e⟩)
  exact Or.inr (Set.mem_iUnion.mpr ⟨n,e⟩)

theorem dense (f : End Ladder.{u}) (n : ℕ) :
    ∃ g ∈ BasisBelow f, AgreeOn n g f := by
  by_cases a : ∃ k, Rigid k f
  · exact ⟨f,⟨le_rfl,Or.inr a⟩,fun _ _ => rfl⟩
  obtain ⟨m,bad⟩ := not_forall.mp (show ¬ Rigid (n+1) f from fun h => a ⟨_,h⟩)
  obtain ⟨l,e⟩ := Classical.not_imp.mp bad
  exact ⟨truncate e,⟨truncate_below e,Or.inl ⟨m,truncate_flat e⟩⟩,match_prefix e l⟩

theorem monotone_head (l : n ≤ m) (a : AgreeOn m g f) : AgreeOn n g f := by
  intro x h
  rcases h with rfl|⟨i,k,rfl⟩|⟨i,k,rfl⟩
  · exact a.base_eq
  · exact a.point (k.trans (by omega : n+2 ≤ m+2))
  · exact a.at_line (k.trans l)

theorem prefix_order (a : f ≤ h) (e : Eventual f) :
    ∃ n, ∀ g ∈ BasisBelow h, AgreeOn n g h → f ≤ g := by
  rcases e with ⟨n,d⟩|⟨n,d⟩
  · exact ⟨n,fun _ t u => flat_covered d a t.1 u⟩
  refine ⟨n,?_⟩
  intro g t u
  let k := f ⊓ₛ g
  have fk : f = k := by
    apply rigid_detect d
    · intro x hx
      have b : f x ≤ g x := (a.1 _).trans (u x hx).ge
      exact le_antisymm (by
        change f x ≤ (f ⊓ₛ g) x
        rw [Hom.meet_app a t.1 x,Cpo.m.cap_left b])
        ((Cpo.m.l a t.1).1 x)
    · intro m _ _ eq
      exact Hom.agree le_rfl (Cpo.m.l a t.1) (next_le m) eq
  exact fk.le.trans (Cpo.m.r a t.1)

theorem dense_directed (f : End Ladder.{u}) : Asc (BasisBelow f) := by
  obtain ⟨k,b,_⟩ := dense f 0
  refine ⟨⟨k,b⟩,?_⟩
  intro g h a t
  obtain ⟨n,c⟩ := prefix_order a.1 a.2
  obtain ⟨m,d⟩ := prefix_order t.1 t.2
  obtain ⟨q,e,v⟩ := dense f (max n m)
  exact ⟨q,e,c q e (monotone_head (le_max_left _ _) v),d q e (monotone_head (le_max_right _ _) v)⟩

theorem dense_lub (f : End Ladder.{u}) : IsLUB (BasisBelow f) f := by
  apply Hom.lub_of_point (dense_directed f)
  intro x
  have e : ∃ n, x ∈ initial n := by
    cases x with
    | base => exact ⟨0,Or.inl rfl⟩
    | pt i => exact ⟨i,Or.inr (Or.inl ⟨i,show i ≤ i+2 by omega,rfl⟩)⟩
    | line i => exact ⟨i,Or.inr (Or.inr ⟨i,le_refl i,rfl⟩)⟩
  obtain ⟨n,l⟩ := e
  obtain ⟨g,h,a⟩ := dense f n
  constructor
  · rintro _ ⟨k,b,rfl⟩
    exact b.1.1 _
  · intro z upper
    exact upper ⟨g,h,a x l⟩

theorem compact_classification (f : End Ladder.{u}) : Compact f ↔ Eventual f := by
  refine ⟨?_,eventual_compact⟩
  intro c
  obtain ⟨g,h,l⟩ := c (dense_directed f) (dense_lub f) le_rfl
  exact (le_antisymm h.1 l) ▸ h.2

theorem omega_end : Omega (End Ladder.{u}) := by
  constructor
  · intro f
    have a : Appr f = BasisBelow f := by
      apply Set.ext
      intro g
      exact ⟨fun h => ⟨h.2,(compact_classification _).mp h.1⟩,fun h => ⟨eventual_compact h.2,h.1⟩⟩
    rw [a]
    exact ⟨dense_directed f,dense_lub f⟩
  exact count_eventual.mono fun _ c => (compact_classification _).mp c

end StableBifiniteness.OneStep

end

/-! ## OneStep.Counterexample -/
noncomputable section
/-!
One endospace does not detect stable bifiniteness. The next one
fails omega-algebraicity. No finiteness or test-domain hypothesis
is required to derive this failure.
-/
universe u
namespace StableBifiniteness.OneStep
open Ladder Set

theorem compact_identity : Compact (Hom.ident Ladder.{u}) := by
  apply rigid_compact (n := 0)
  intro m _
  exact ⟨(fun h => nomatch (show pt (m%2) = (base : Ladder.{u}) from h)),
    fun h => nomatch (show pt (m+2) = (base : Ladder.{u}) from h)⟩

theorem not_bifinite : ¬ StableBifinite Ladder.{u} := by
  intro h
  obtain ⟨p,k,e⟩ := compact_identity h.1 h.2 le_rfl
  have v := k.2
  rw [le_antisymm k.1 e] at v
  have inj : Function.Injective (pt : ℕ → Ladder.{u}) := fun _ _ he => pt.inj he
  exact Set.infinite_univ ((v.preimage inj.injOn).subset (fun n _ => ⟨pt n,rfl⟩))

def seeds : Set Ladder.{u} := {pt 0,pt 1,pt 2}

theorem seeds_finite : seeds.{u}.Finite :=
  ((Set.finite_singleton _).insert _).insert _

theorem propagation {B : Set Ladder.{u}} (s : seeds ⊆ B)
    (step : ∀ n, pt (n%2) ∈ B → pt (n+2) ∈ B → pt (n+3) ∈ B) (m : ℕ) : pt (m+2) ∈ B := by
  induction m with
  | zero => exact s (Or.inr (Or.inr rfl))
  | succ n ih =>
    apply step n _ ih
    apply s
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with a|a
    · exact Or.inl (congrArg pt a)
    exact Or.inr (Or.inl (congrArg pt a))

theorem unbounded_size {B : Set Ladder.{u}} (h : ∀ n, pt (n+2) ∈ B) : ¬ B.Finite := by
  intro fin
  have inj : Function.Injective (fun n : ℕ => (pt (n+2) : Ladder.{u})) :=
    fun _ _ e => Nat.add_right_cancel (pt.inj e)
  exact Set.infinite_univ ((fin.preimage inj.injOn).subset (fun n _ => h n))

/-- Select any subset of the even moving points. No two occur on one line. -/
def marked (H : Set ℕ) (i : ℕ) := ∃ k ∈ H, i = 2*k+2

open Classical in
def select (H : Set ℕ) (i : ℕ) : Ladder.{u} := if marked H i then pt i else base

def evenOn (m : ℕ) := if m%2 = 0 then m+2 else m+3

theorem even_inc (m : ℕ) : Inc (evenOn m) m := by
  unfold Inc evenOn
  split <;> omega

theorem even_only {H : Set ℕ} {m i : ℕ} (a : Inc i m) (k : marked H i) : i = evenOn m := by
  obtain ⟨n,_,e⟩ := k
  unfold Inc at a
  unfold evenOn
  split <;> omega

theorem select_ok (H : Set ℕ) :
    Respects (Hom.ident Ladder.{u}) (levels base (select H) (fun n => select H (evenOn n))) := by
  classical
  apply levels_respect
  · intro i
    exact ⟨bottom _,by simp only [Hom.ident_app,select]; split <;> first | exact le_rfl | exact bottom _⟩
  · intro n
    refine ⟨bottom _,?_⟩
    simp only [Hom.ident_app,select]
    split
    · exact (on_line.mpr (even_inc n))
    · exact bottom _
  intro i m a z
  by_cases t : marked H (evenOn m)
  · rw [show select H (evenOn m) = (pt (evenOn m) : Ladder.{u}) from ite_eq_left t]
    apply selected_point (f := Hom.ident Ladder) a (even_inc m)
    · intro e
      exact ite_eq_left (e.symm ▸ t : marked H i)
    · intro ne
      exact ite_eq_right (fun h => ne (even_only a h))
  have t' : ¬ marked H i := fun h => t ((even_only a h) ▸ h)
  simp only [select,ite_eq_right t',ite_eq_right t]
  exact ⟨fun e => ⟨e,e.trans (bottom _)⟩,And.left⟩

def decode (p : End Ladder.{u}) : Set ℕ := {n | p (pt (2*n+2)) = pt (2*n+2)}

theorem codes (H : Set ℕ) : ∃ p : End Ladder.{u}, p ≤ Hom.ident Ladder ∧ decode p = H := by
  classical
  refine ⟨_,(select_ok H).below,?_⟩
  apply Set.ext
  intro n
  change select H (2*n+2) = (pt (2*n+2) : Ladder.{u}) ↔ _
  unfold select
  split
  · next t =>
      obtain ⟨k,hk,e⟩ := t
      exact ⟨fun _ => (show k = n by omega) ▸ hk,fun _ => rfl⟩
  · next t => exact ⟨(fun h => nomatch h),fun h => (t ⟨n,h,rfl⟩).elim⟩

end StableBifiniteness.OneStep

end

/-! ## OneStep.Second -/
noncomputable section
/-!
The second space actually has uncountably many compact elements.
A two-valued map with compact threshold and compact top value is
compact even when its lower value is noncompact. The argument works
also with the least-input convention.
-/
universe u v
namespace StableBifiniteness.OneStep
open Ladder Set
variable {X : Type u} {Y : Type v} [PartialOrder X] [Cpo X] [PartialOrder Y] [Cpo Y]

theorem two_values {k : X} {a b : Y}
    (c : Compact k) (l : a ≤ b) (h : Compact b) : Compact (threshold c l) := by
  apply compact_test (finite_singleton k)
  · rintro _ rfl
    rw [high c l le_rfl]
    exact h
  intro g fg test
  have top := test k rfl
  have eq : threshold c l k = g k := le_antisymm top (fg.1 k)
  apply Hom.below le_rfl fg
  intro t
  by_cases e : k ≤ t
  · rw [high c l e,← high c l (le_refl k),eq]
    exact g.mono e
  have z : ¬ k ≤ Cpo.zero := fun u => e (u.trans (Cpo.bot _))
  rw [low c l e,← low c l z,Hom.agree le_rfl fg (Cpo.bot _) eq]
  exact g.mono (Cpo.bot _)

abbrev MinimumHom (X : Type u) (Y : Type v) [PartialOrder X] [PartialOrder Y] [Cpo X] [Cpo Y] :=
  {f : X ⇒ₛ Y // LeastInputs f.val}

abbrev MinimumEnd (X : Type u) [PartialOrder X] [Cpo X] := MinimumHom X X

theorem least_down {f g : X ⇒ₛ Y} (h : f ≤ g) (l : LeastInputs g.val) :
    LeastInputs f.val := by
  intro x b e
  obtain ⟨a,ax,k,m⟩ := l x b (e.trans (h.1 _))
  exact ⟨a,ax,h.2 ax e k,fun t tx u => m t tx (u.trans (h.1 _))⟩

theorem compact_minimum (f : MinimumHom X Y) (c : Compact f.val) : Compact f := by
  intro S t d l r
  have a : Asc (Subtype.val '' S : Set (X ⇒ₛ Y)) := d.image (fun _ _ h => h)
  obtain ⟨v,h⟩ := Cpo.complete a
  have vt : v ≤ t.val := h.2 (by rintro _ ⟨i,hi,rfl⟩; exact l.1 hi)
  have tv : t ≤ (⟨v,least_down vt t.property⟩ : MinimumHom X Y) :=
    l.2 (fun {i} hi => h.1 ⟨i,hi,rfl⟩)
  obtain ⟨_,⟨i,hi,rfl⟩,p⟩ := c a h (show f.val ≤ v from r.trans tv)
  exact ⟨i,hi,p⟩

theorem two_values_minimum {k : X} {a b : Y} (c : Compact k) (l : a ≤ b) (h : Compact b) :
    Compact (⟨threshold c l,allowed_threshold c l rfl⟩ : MinimumHom X Y) :=
  compact_minimum _ (two_values c l h)

theorem ident_above : ¬ Hom.ident Ladder.{u} ≤ Cpo.zero := by
  intro l
  exact (show False from l.1 (pt 0))

theorem second_codes (H : Set ℕ) :
    ∃ f : End (End Ladder.{u}), Compact f ∧ LeastInputs f.val ∧
      decode (f Cpo.zero) = H := by
  obtain ⟨p,h,e⟩ := codes.{u} H
  exact ⟨threshold compact_identity h,two_values compact_identity h compact_identity,
    allowed_threshold compact_identity h rfl,by rw [low _ _ ident_above,e]⟩

end StableBifiniteness.OneStep

end

/-! ## Integrated -/
noncomputable section
/-!
The third main theorem, including the closure under all finite sets of
arguments, the two conventions, and injections into the compact elements.
-/
universe u
namespace StableBifiniteness.OneStep
open Ladder Set

variable {X : Type u} [PartialOrder X]

/-- Amadio and Curien, Def. 12.4.9. Take all minimal upper bounds of finite subsets of the
downward closure. The empty subset is admitted. -/
def mubDown (A : Set X) : Set X :=
  {x | ∃ F : Set X, F.Finite ∧ (∀ z ∈ F, ∃ y ∈ A, z ≤ y) ∧
    x ∈ upperBounds F ∧ ∀ y ∈ upperBounds F, y ≤ x → x ≤ y}

/-- Least set containing S and closed under the mub-down operator. -/
def miClosure (S : Set X) : Set X := {x | ∀ A : Set X, S ⊆ A → mubDown A ⊆ A → x ∈ A}

def MIInfinity (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : Set X, S.Finite → (∀ x ∈ S, Compact x) → (miClosure S).Finite

theorem down_member {A : Set X} (h : mubDown A ⊆ A) {x y : X} (a : y ∈ A) (e : x ≤ y) :
    x ∈ A := by
  apply h
  refine ⟨{x},Set.finite_singleton _,?_,?_,?_⟩
  · rintro _ rfl
    exact ⟨_,a,e⟩
  · rintro _ rfl
    exact le_rfl
  exact fun _ u _ => u rfl

theorem seeds_infinite : (miClosure seeds.{u}).Infinite := by
  apply unbounded_size
  intro m A s cl
  apply propagation s _ m
  intro n a x
  apply down_member cl _ (next_le n)
  apply cl
  refine ⟨{pt (n%2),pt (n+2)},(Set.finite_singleton _).insert _,?_,?_,?_⟩
  · rintro _ (rfl|rfl)
    · exact ⟨_,a,le_rfl⟩
    · exact ⟨_,x,le_rfl⟩
  · rintro _ (rfl|rfl)
    · exact anchor_le n
    · exact here_le n
  exact fun _ k => (step_mub n).least (k (Or.inl rfl)) (k (Or.inr rfl))

theorem not_mi : ¬ MIInfinity Ladder.{u} :=
  fun h => seeds_infinite (h seeds seeds_finite (fun _ _ => all_compact _))

def HeightTwo (X : Type u) [PartialOrder X] : Prop :=
  (∃ a b c : X, a < b ∧ b < c) ∧ (∀ a b c d : X, a < b → b < c → c < d → False)

theorem height_two : HeightTwo Ladder.{u} := by
  constructor
  · exact ⟨base,pt 2,line 0,lt_of_le_not_ge (bottom _) (fun h => h),
      lt_of_le_not_ge (here_le 0) (fun h => h)⟩
  intro a b c d ab bc cd
  cases c with
  | base => exact bc.not_ge (bottom _)
  | line n => exact cd.ne (above_line cd.le)
  | pt i =>
    have eq := (below_point bc.le).resolve_right bc.ne
    exact ab.not_ge (eq.le.trans (bottom _))

theorem bounded_complete (S : Set Ladder.{u}) (b : BddAbove S) : ∃ z, IsLUB S z := by
  by_cases ne : S.Nonempty
  · by_cases l : ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x
    · have d : Asc S := by
        refine ⟨ne,?_⟩
        intro x y a c
        rcases l x a y c with e|e
        · exact ⟨y,c,e,le_rfl⟩
        · exact ⟨x,a,le_rfl,e⟩
      obtain ⟨v,a,c⟩ := greatest d
      exact ⟨v,c,fun _ m => m a⟩
    obtain ⟨x,hx⟩ := not_forall.mp l
    obtain ⟨a,h⟩ := Classical.not_imp.mp hx
    obtain ⟨y,hy⟩ := not_forall.mp h
    obtain ⟨c,k⟩ := Classical.not_imp.mp hy
    obtain ⟨w,wS⟩ := b
    exact ⟨w,wS,fun _ d => (unique_bound (fun e => k (Or.inl e)) (fun e => k (Or.inr e))
      (wS a) (wS c) (d a) (d c)).le⟩
  exact ⟨base,fun x a => (ne ⟨x,a⟩).elim,fun x _ => bottom x⟩

/-- The first endospace is identical up to order isomorphism in the two conventions. -/
def firstIso : End Ladder.{u} ≃o MinimumEnd Ladder.{u} :=
  orderIso (fun f => ⟨f,all_least f⟩) (fun g => ⟨g.val,rfl⟩) (fun _ _ => Iff.rfl)

def ManyCompacts (X : Type u) [PartialOrder X] : Prop :=
  Nonempty (Set ℕ ↪ {x : X // Compact x})

theorem many_second : ManyCompacts (End (End Ladder.{u})) ∧
    ManyCompacts (MinimumEnd (End Ladder.{u})) := by
  choose f c a d using second_codes.{u}
  have i : Function.Injective f := by
    intro x y e
    rw [← d x,← d y,e]
  exact ⟨⟨⟨fun H => ⟨f H,c H⟩, fun _ _ e => i (congrArg Subtype.val e)⟩⟩,
      ⟨⟨fun H => ⟨⟨f H,a H⟩,compact_minimum _ (c H)⟩,
        fun _ _ e => i (congrArg Subtype.val (congrArg Subtype.val e))⟩⟩⟩

/-- The ladder has an ω-algebraic first space under both conventions and fails stable bifiniteness. -/
theorem one_step :
    Countable Ladder.{u} ∧ Omega Ladder.{u} ∧ HeightTwo Ladder.{u} ∧
    (∀ x : Ladder.{u}, Compact x ∧ (Iic x).Finite) ∧
    (∀ S : Set Ladder.{u}, BddAbove S → ∃ z, IsLUB S z) ∧
    ¬ MIInfinity Ladder.{u} ∧ ¬ StableBifinite Ladder.{u} ∧
    (∀ f : End Ladder.{u}, LeastInputs f.val) ∧
    Omega (End Ladder.{u}) ∧ Omega (MinimumEnd Ladder.{u}) ∧
    ManyCompacts (End (End Ladder.{u})) ∧ ManyCompacts (MinimumEnd (End Ladder.{u})) :=
  ⟨inferInstance,omega_ladder,height_two,fun x => ⟨all_compact x,finite_ideal x (all_compact x)⟩,
    bounded_complete,not_mi,not_bifinite,all_least,omega_end,omega_iso firstIso omega_end,many_second⟩

end StableBifiniteness.OneStep

end
