From det Require Import prelude.
From mathcomp Require Import all_ssreflect.
From det Require Import lang sig_lattice.

Fixpoint compat_type x y :=
  match x, y with
  | b Exp, b Exp => true
  | b (d _), b (d _) => true
  | arr input a xb, arr input a' b' => compat_type a a' && compat_type xb b'
  | arr output a xb, arr output a' b' => compat_type a a' && compat_type xb b'
  | _, _ => false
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

Lemma compat_type_WS x y: 
  (compat_type (weak x) y = compat_type x y) *
  (compat_type y (weak x) = compat_type y x) *
  (compat_type (strong x) y = compat_type x y) *
  (compat_type y (strong x) = compat_type y x).
Proof.
  suffices H b: compat_type (weak_aux b x) y = compat_type x y.
    by rewrite !H !(compat_type_comm y) !H.
  by elim: x y b => [[]//|[]f Hf a Ha]/=[//|[]//f' a'] b; f_equal.
Qed.

Hint Resolve compat_type_refl : core.

Lemma compat_type_min_max A B: 
  compat_type A B -> 
    (compat_type A (min A B)) *
    (compat_type A (max A B)) *
    (compat_type (min A B) A) *
    (compat_type (max A B) A).
Proof.
  move=> ab.
  suffices H b: compat_type A (minF b A B) by rewrite !(compat_type_comm _ A) !H.
  by elim: A B b ab => [[|d]//|[] f Hf a Ha]/=[[|d']|[]f' a'][]//= /andP[/Hf ->/Ha->].
Qed.

Lemma compat_type_WSE s t:
  compat_type s t -> (weak s = weak t) * (strong s = strong t).
Proof.
  move=> C.
  suffices H b: weak_aux b s = weak_aux b t by rewrite !H.
  by elim: s t b C => [[|d]//|[] f Hf a Ha]/=[[|d']|[]f' a'][]//= /andP[/Hf ->/Ha->].
Qed.

Lemma compat_type_min_max_WS  {x y}: 
  compat_type x y -> 
    (max y (strong x) = y) * (max (strong x) y = y) *
    (min y (weak x) = y) * (min (weak x) y = y) *
    (max y (weak x) = weak x) * (max (weak x) y = weak x) *
    (min y (strong x) = strong x) * (min (strong x) y = strong x).
Proof.
  move=> ab.
  suffices H b: (minF b (weak_aux b x) y = y) * (minF b (weak_aux (~~b) x) y = weak_aux (~~b) x) .
    by rewrite !(minP.(C) _ y) !H.
  by elim: x y b ab => [[|d]//|[] f Hf a Ha]/=[[|d']|[]f' a'][]//= /andP[/Hf{}Hf /Ha{}Ha];
  rewrite !Hf !Ha//.
Qed.

Lemma compat_type_wm x y:
  compat_type x y -> 
    (weak (min x y) = weak x) * (strong (min x y) = strong x) *
    (weak (max x y) = weak x) * (strong (max x y) = strong x).
Proof.
  move=> xy.
  suffices H b1 b2: weak_aux b1 (minF b2 x y) = weak_aux b1 x by rewrite !H.
  by elim: x y xy b1 b2 => [[|d]|[] f Hf a Ha] [[|d']|[]f' a']//=/andP[H1 H2] b1 b2; rewrite !Hf// !Ha//.
Qed.

Lemma compat_type_wm1 x y:
  compat_type x y -> min x y = weak x -> (weak x = x) * (weak y = y).
Proof.
  move: true; elim: x y => [[|[]]|[] f Hf a Ha][[|[]]|[]f' a'][]//=/andP[H1 H2][H3 H4];
  by have{}Hf:= Hf _ _ H1 H3; have{}Ha := Ha _ _ H2 H4; rewrite !Hf !Ha//.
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

(* Section cincl.
  Definition cincl s1 s2 := compat_type s1 s2 && incl s1 s2.

  Lemma cincl_weakr t1 t2: cincl t1 t2 -> cincl t1 (weak t2).
  Proof. by rewrite/cincl => /andP[C1 I1]; rewrite compat_type_WS incl_weakr//C1. Qed.

  Lemma cincl_weakrR t1 t2: compat_type t1 t2 -> cincl t1 (weak t2).
  Proof. by rewrite/cincl => C1; rewrite compat_type_WS C1 compat_type_incl_weak//. Qed.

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

  Hint Resolve cincl_refl : core.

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
End cincl. *)