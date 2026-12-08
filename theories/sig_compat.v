From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import lang sig_lattice.
From det Require Import finmap ctx.
Open Scope fset_scope.

Definition env := {fmap nat -> S}.

Fixpoint varse t : {fset nat} :=
  match t with
  | b (Var v) => [fset v]
  | b (Exp | d _) => fset0
  | arr m l r => varse l `|` varse r
end.

(* Record envP (e:env) := {
  idempotent : fdisjoint (domf e) (varsU (map varse (codom e)));
}. *)

Fixpoint compat_type x y :=
  match x, y with
  | b Exp, b Exp => true
  | b (d _), b (d _) => true
  | b (Var _), b (Var _) => true
  | arr input a xb, arr input a' b' => compat_type a a' && compat_type xb b'
  | arr output a xb, arr output a' b' => compat_type a a' && compat_type xb b'
  | b Exp, (d _) => false
  end.

Lemma compat_type_arr m m' t1 t2 t1' t2':
  compat_type (arr m t1 t2) (arr m' t1' t2') = 
    [&& m == m', compat_type t1 t1' & compat_type t2 t2'].
Proof. case: m; case: m' => //. Qed.

Lemma compat_type_refl x: compat_type x x.
Proof. elim: x => [[|[]]//|[]//= _ -> _ ->]//. Qed.

Lemma compat_type_trans2 a b c: 
  compat_type a b -> compat_type a c = compat_type b c.
Proof.
  elim: a b c => [[|[]] [[|[]]|]//|];
  move=> []/=f IHf a IHa [[|[]]//|[]f1 a1]//[[|[]]//|[]]//=;
  move=> f2 a2 /andP[/IHf {}IHf /IHa {}IHa]; f_equal; auto.
Qed.

Lemma compat_type_trans : transitive compat_type.
Proof. move=> B A C /compat_type_trans2 ->//. Qed.

Lemma compat_type_comm x y: compat_type x y = compat_type y x.
Proof. by elim: x y => [[|[]][[|[]]|[]]//|] [] f Hf a Ha [[|[]]|[] f1 a1]//=; f_equal. Qed.

Lemma compat_type_comm1 x y: compat_type x y -> compat_type y x.
Proof. by rewrite compat_type_comm. Qed.

Lemma compat_type_weakL x y: 
  (compat_type (weak x) y = compat_type x y)
with compat_type_strongL x y: 
  (compat_type (strong x) y = compat_type x y).
Proof.
  by case: x => [[|[]]|[] f a]/=; case: y => [[|[]]|[] f1 a1]//=; f_equal; auto.
  by case: x => [[|[]]|[] f a]/=; case: y => [[|[]]|[] f1 a1]//=; f_equal; auto.
Qed.

Lemma compat_type_weak x y: 
  (compat_type (weak x) y = compat_type x y) * (compat_type y (weak x) = compat_type y x).
Proof. rewrite (compat_type_comm _ (weak _)) (compat_type_comm y) compat_type_weakL//. Qed.

Lemma compat_type_min A B C D:
  compat_type A B -> compat_type B C -> compat_type C D -> compat_type (min A C) (min B D)
with compat_type_max A B C D:
  compat_type A B -> compat_type B C -> compat_type C D -> compat_type (max A C) (max B D).
Proof.
  all: rewrite/max/min in compat_type_min compat_type_max *.
  - by case Z: B => [[|[]]|[] f a]; case Y: C => [[|[]]|[] f1 a1]//=;
    case W: A => [[|[]]|[] f2 a2]; case K: D => [[|[]]|[] f3 a3] //=;
    move=> /andP[H1 H2] /andP[H3 H4] /andP[H5 H6]; apply/andP; auto.
  - by case Z: B => [[|[]]|[] f a]; case Y: C => [[|[]]|[] f1 a1]//=;
    case W: A => [[|[]]|[] f2 a2]; case K: D => [[|[]]|[] f3 a3] //=;
    move=> /andP[H1 H2] /andP[H3 H4] /andP[H5 H6]; apply/andP; auto.
Qed.

Hint Resolve compat_type_refl : core.

Lemma compat_type_minR A B: compat_type A B -> compat_type A (min A B).
Proof. rewrite -{2}(@min_refl A); apply: compat_type_min => //. Qed.

Lemma compat_type_minL A B: compat_type A B -> compat_type (min A B) A.
Proof. rewrite (compat_type_comm _ A); apply compat_type_minR. Qed.

Lemma compat_type_maxR A B: compat_type A B -> compat_type A (max A B).
Proof. rewrite -{2}(@max_refl A); apply: compat_type_max => //. Qed.

Lemma compat_type_maxL A B: compat_type A B -> compat_type (max A B) A.
Proof. rewrite (compat_type_comm _ A); apply compat_type_maxR. Qed.

Lemma incl_weak2 s t : incl s t -> incl (weak s) (weak t)
with not_incl_strong s t : not_incl s t -> not_incl (strong s) (strong t).
Proof.
  case: s => [[|[]]|[] f1 a1]; case: t => [[|[]]|[] f2 a2]//=; 
  rewrite?pred_is_max//?incl_arr/=.
  (*IMPOSSIBLE*)
Abort.

Lemma comp_weak s t : compat_type s t -> (weak s) = (weak t)
with comp_strong s t : compat_type s t -> (strong s) = (strong t).
Proof.
  by case: s => [[|[]]|[] f1 a1]; case: t => [[|[]]|[] f2 a2]//= => /andP[+/comp_weak ->];
    [move=> /comp_strong|move=> /comp_weak] => ->.
  by case: s => [[|[]]|[] f1 a1]; case: t => [[|[]]|[] f2 a2]//= => /andP[+/comp_strong ->];
    [move=> /comp_weak|move=> /comp_strong] => ->.
Qed.

Lemma compat_type_incl_weak  {A B}: compat_type A B -> incl A (weak B)
with compat_type_incl_strong {A B}: compat_type B A -> max B  (strong A) == B.
Proof.
  all: rewrite/incl/min/max in compat_type_incl_weak compat_type_incl_strong *.
  - case: A => /=[[|[]]|[]s1 s2]//;
    case: B => /=[[|[]]|[]s3 s4]// => /andP[C1 C2]; apply/eqP; f_equal; apply/eqP => /=; auto.
  - case: A => /=[[|[]]|[]s1 s2]//;
    case: B => /=[[|[]]|[]s3 s4]// => /andP[C1 C2]; apply/eqP; f_equal; apply/eqP; auto.
Qed.

Lemma compat_type_weak_eq  {A B}: compat_type A B -> weak A = (weak B)
with compat_type_strong_eq {A B}: compat_type A B -> strong A = strong B.
Proof.
  all: rewrite/incl/min/max in compat_type_weak_eq compat_type_strong_eq *.
  - case: A => /=[[|[]]|[]s1 s2]//;
    case: B => /=[[|[]]|[]s3 s4]// => /andP[C1 C2]; f_equal => /=; auto.
  - case: A => /=[[|[]]|[]s1 s2]//;
    case: B => /=[[|[]]|[]s3 s4]// => /andP[C1 C2]; f_equal => /=; auto.
Qed.

Lemma min_weak_compat t1 t2: compat_type t1 t2 -> min (weak t1) t2 = t2
with max_string_compat t1 t2: compat_type t1 t2 -> max (strong t1) t2 = t2.
Proof.
  all: rewrite/min/max in min_weak_compat max_string_compat *.
  all: case: t1 => [[|[]]|[] tl1 tr1]; case: t2 => [[|[]]|[] tl2 tr2]//=;
    move=> /andP[C1 C2]; f_equal; auto.
Qed.

Global Hint Resolve compat_type_refl : core.

Lemma compat_type_arrP q m a' b':
  reflect (exists a b, 
    [/\ q = arr m a b, compat_type a a' & compat_type b b']) 
  (compat_type q (arr m a' b')).
Proof.
  case: q => [b|m' a b].
    replace (compat_type _ _) with false; last by (case: b => >; case: m).
    by constructor => -[x[y[]]].
  rewrite compat_type_arr.
  case B: (_ && _); constructor.
    by move: B => /and3P[/eqP->H1 H2]; do 3 eexists => //.
  apply/contraFnot/B => -[x[y[[???]]]]; subst.
  by move=> ->; rewrite eqxx.
Qed.

Section cincl.
  Definition cincl s1 s2 := compat_type s1 s2 && incl s1 s2.

  Lemma cincl_weakr t1 t2: cincl t1 t2 -> cincl t1 (weak t2).
  Proof. by rewrite/cincl => /andP[C1 I1]; rewrite compat_type_weak incl_weakr//C1. Qed.

  Lemma cincl_weakrR t1 t2: compat_type t1 t2 -> cincl t1 (weak t2).
  Proof. by rewrite/cincl => C1; rewrite compat_type_weak C1 compat_type_incl_weak//. Qed.

  Lemma cincl_weakeq t1 t2: cincl t1 t2 -> (weak t1) = (weak t2).
  Proof. by move=> /andP[/compat_type_weak_eq]. Qed.

  Lemma cinclR_min C A B: cincl C A -> cincl C B -> cincl C (min A B) .
  Proof.
    rewrite/cincl => /andP[cca ica] /andP[ccb icb].
    rewrite inclR_min// andbT.
    apply/compat_type_trans/compat_type_minR => //.
    by apply/compat_type_trans/ccb; rewrite compat_type_comm.
  Qed.

  Lemma cinclL_min C A B: compat_type A B -> (cincl B C || cincl A C) -> cincl (min A B) C.
  Proof.
    move=> cab /orP[]/andP[C1 I1]; rewrite /cincl; apply/andP; split.
      by rewrite compat_type_comm min_comm; apply/compat_type_trans/compat_type_minR; rewrite compat_type_comm.
      by rewrite min_comm inclL_min.
      by rewrite compat_type_comm; apply/compat_type_trans/compat_type_minR; rewrite//compat_type_comm.
    by rewrite inclL_min.
  Qed.

  Lemma cincl_trans : transitive cincl.
  Proof. by move=> x y z /andP[C1 I1] /andP[C2 I2]; rewrite /cincl (incl_trans I1 I2) (compat_type_trans C1 C2). Qed.

  Lemma cincl_refl: reflexive cincl.
  Proof. by rewrite /cincl/reflexive => x; rewrite compat_type_refl incl_refl. Qed.

  Lemma cincl_arr m m' a b a' b':
    cincl (arr m a b) (arr m' a' b') =
      [&& m' == m, (if m == input then cincl a' a else cincl a a') & cincl b b'].
  Proof.
    rewrite/cincl/=; case: m; case: m' => //; rewrite incl_arr/= -!andbA; f_equal.
      by apply: compat_type_comm.
      by case: compat_type => //; rewrite andbF.
    by case: compat_type => //=; rewrite andbF.
  Qed.

  Lemma cincl_arrP q m a' b':
    reflect (exists a b, 
      [/\ q = arr m a b,
        (if m == input then cincl a' a else cincl a a') & cincl b b']) 
    (cincl q (arr m a' b')).
  Proof.
    case: q => [b|m' a b].
      replace (cincl _ _) with false; last by (case: b => >; case: m).
      by constructor => -[x[y[]]].
    rewrite cincl_arr.
    case B: (_ && _); constructor.
      by move: B => /and3P[/eqP->H1 H2]; do 4 eexists => //.
    apply/contraFnot/B => -[x[y[[???]]]]; subst.
    by move=> ->; rewrite eqxx.
  Qed.
End cincl.

Global Hint Resolve cincl_refl : core.
