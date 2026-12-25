(* FAR7_Block2_Base.v — Shared BB(7) 2-bit macro-block explicit-DFA FAR framework on busycoq PR #126 *)
From BusyCoq Require Export Individual72 CTL HashTable Helper.
From Coq Require Export List ZArith String PArray PrimInt63.
Require Uint63.
Export ListNotations.

Module DH7B := DHTMFromTM BB72.
Module BTM72 := BlockTMFromDHTM DH7B.TMCtx.

Module ExplicitBlock2DFA <: CTLCtx Uint63_K BTM72.BlockTMCtx.
  Local Open Scope uint63_scope.
  (* Each DFA state holds transitions for 2-bit blocks: ((00, 01), (10, 11)) *)
  Definition config_t := list ((Uint63.int * Uint63.int) * (Uint63.int * Uint63.int)).
  Definition global_state_t :=
    (PArray.array Uint63.int * PArray.array Uint63.int *
     PArray.array Uint63.int * PArray.array Uint63.int)%type.
  Definition global_state_init (cfg : config_t) : global_state_t :=
    let n := Uint63.of_Z (Z.of_nat (List.length cfg)) in
    let a0 := PArray.make n 0 in
    let a1 := PArray.make n 0 in
    let a2 := PArray.make n 0 in
    let a3 := PArray.make n 0 in
    let fix fill (i : Uint63.int) (l : config_t) x0 x1 x2 x3 : global_state_t :=
      match l with
      | [] => (x0, x1, x2, x3)
      | ((d0, d1), (d2, d3)) :: r =>
          fill (Uint63.add i 1) r
               (PArray.set x0 i d0) (PArray.set x1 i d1)
               (PArray.set x2 i d2) (PArray.set x3 i d3)
      end in
    fill 0 cfg a0 a1 a2 a3.
  Definition dfa_state_0 : Uint63_K.K := 0.
  Definition dfa_trans (k : Uint63_K.K) (v : BTM72.BlockTMCtx.Sym) (_ : dir) (gs : global_state_t) :=
    let '(x0, x1, x2, x3) := gs in
    let k' :=
      match v with
      | [] => PArray.get x0 k
      | [S0; S0] => PArray.get x0 k
      | [S0; S1] => PArray.get x1 k
      | [S1; S0] => PArray.get x2 k
      | [S1; S1] => PArray.get x3 k
      | _ => 0
      end in
    (k', gs).
End ExplicitBlock2DFA.

Module FarB2 := FAR Uint63_K BTM72.BlockTMCtx ExplicitBlock2DFA.

Ltac check_mirror_id7_b2 :=
  split;
  [intros q s Htr; destruct q, s; cbv in Htr |- *; congruence
  |intros q s w d q' Htr; destruct q, s; cbv in Htr |- *; inversion Htr; subst; reflexivity].

Lemma prove_far7_b2_orig : forall (tm : TM) (dfa : ExplicitBlock2DFA.config_t) (bmaxT maxS maxT T : N),
  FarB2.FAR_decide_nonhalt (BTM72.map_TM 2%nat bmaxT tm) dfa maxS maxT T = true ->
  ~halts tm c0.
Proof.
  intros tm dfa bmaxT maxS maxT T H.
  rewrite halts_halts'. apply DH7B.map_nonhalt.
  epose proof (FarB2.FAR_decide_nonhalt_spec (BTM72.map_TM 2%nat bmaxT tm) dfa maxS maxT T H) as H1.
  rewrite FarB2.TM.halts_halts' in H1.
  eapply BTM72.inv_map_nonhalt_c0.
  2: apply H1.
  discriminate.
Qed.

Lemma prove_far7_b2_mir : forall (tm tm_m : TM) (dfa : ExplicitBlock2DFA.config_t) (bmaxT maxS maxT T : N),
  Perm (flip tm) tm_m (fun q => q) ->
  FarB2.FAR_decide_nonhalt (BTM72.map_TM 2%nat bmaxT tm_m) dfa maxS maxT T = true ->
  ~halts tm c0.
Proof.
  intros tm tm_m dfa bmaxT maxS maxT T HP Hdec Hh.
  apply flip_halts in Hh.
  apply (perm_nonhalt _ _ _ A tape0 HP (prove_far7_b2_orig tm_m dfa bmaxT maxS maxT T Hdec)).
  exact Hh.
Qed.
