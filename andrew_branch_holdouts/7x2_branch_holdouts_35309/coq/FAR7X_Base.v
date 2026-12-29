(* FAR7X_Base.v — Extended BB(7) pushdown-stack FAR framework built on ccz181078/busycoq (CTL.FAR + CTL72).
   Instantiates 6 additional FAR functor combinations over BusyCoq.CTL.FAR (zero new soundness proof burden)
   plus Ext_CTL delegating deep/wide RWL_mod_FAR / RNGS_mod_QSym_FAR calls to CTL72.decide_nonhalt. *)
From Coq Require Export NArith ZArith String List Bool.
From Coq Require Import Lia.
From BusyCoq Require Export Individual72 CTL72 CTL7_Decider_Base.
Import ListNotations.

Open Scope N_scope.
Open Scope string_scope.

Module FAR7X_Mod.
  Import CTLDecider72.

  (* 1. FAR_RWL_mod_QSym: QSym TapeHistory + RWL_mod + FAR *)
  Module Ctx_RWL_mod_QSym := RWL_mod TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx.
  Module FAR_RWL_mod_QSym := FAR
    Ctx_RWL_mod_QSym.ListInt3Hash
    TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_RWL_mod_QSym.CTLCtx.

  (* 2. FAR_CPS_LRU_QSym: QSym TapeHistory + CPS_LRU + FAR *)
  Module Ctx_CPS_LRU_QSym := CPS_LRU TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx.
  Module FAR_CPS_LRU_QSym := FAR
    Ctx_CPS_LRU_QSym.List2IntHash
    TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_CPS_LRU_QSym.CTLCtx.

  (* 3. FAR_CPS_LRU_BD: BlockTM + CPS_LRU_BD + FAR *)
  Module FAR_CPS_LRU_BD := FAR
    Ctx_CPS_LRU_BD.List2IntHash
    BlockTMFromDHTM.BlockTMCtx
    Ctx_CPS_LRU_BD.CTLCtx.

  (* 4. FAR_RNGS_mod: BlockTM + RNGS_mod + FAR *)
  Module FAR_RNGS_mod := FAR
    Ctx_RNGS_mod.ListInt113Hash
    BlockTMFromDHTM.BlockTMCtx
    Ctx_RNGS_mod.CTLCtx.

  (* 5. FAR_NG_QSym & FAR_NG_Sym: TapeHistory + NGramCPS + FAR *)
  Module FAR_NG_QSym := FAR
    Ctx_NG_QSym.ListIntHash
    TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_NG_QSym.CTLCtx.
  Module FAR_NG_Sym := FAR
    Ctx_NG_Sym.ListIntHash
    TapeHistoryImpl.ListSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_NG_Sym.CTLCtx.

  (* 6. 2-layer BlockTM + QSym TapeHistory + FAR *)
  Module TH_Blk := CTL.TapeHistoryImpl BlockTMFromDHTM.BlockTMCtx.

  Module Ctx_RWL_BQSym := RWL_mod TH_Blk.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx.
  Module FAR_RWL_BQSym := FAR
    Ctx_RWL_BQSym.ListInt3Hash
    TH_Blk.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_RWL_BQSym.CTLCtx.

  Module Ctx_CPS_BQSym := CPS_LRU TH_Blk.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx.
  Module FAR_CPS_BQSym := FAR
    Ctx_CPS_BQSym.List2IntHash
    TH_Blk.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_CPS_BQSym.CTLCtx.

  Module Ctx_RNGS_BQSym := RNGS_mod TH_Blk.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx.
  Module FAR_RNGS_BQSym := FAR
    Ctx_RNGS_BQSym.ListInt113Hash
    TH_Blk.ListQSymTapeHistoryTMFromDHTM.TapeHistoryTMCtx
    Ctx_RNGS_BQSym.CTLCtx.

  Definition blk_is_s0 (ls : list DHTMFromTM.TMCtx.Sym) : bool :=
    forallb (DHTMFromTM.TMCtx.sym_eqb DHTMFromTM.TMCtx.s0) ls.

  Definition bqsym_is_s0 (p : BlockTMFromDHTM.BlockTMCtx.Sym * TH_Blk.ListQSymHash.K) : bool :=
    let '(a, b) := p in
    andb (blk_is_s0 a) (Ctx_RNGS_mod_QSym.is_nil b).

  Inductive ExtDeciderParameter :=
  | RWL_mod_QSym_FAR (maxT maxS hl1 hl2 hlru mnc mod_ rl1 rl2 : N)
  | CPS_LRU_QSym_FAR (maxT maxS hl1 hl2 hlru cl1 cl2 cl3 : N)
  | CPS_LRU_BD_FAR (maxT maxS bsz bmaxT len1 len2 : N)
  | RNGS_mod_FAR (maxT maxS bsz bmaxT mnc mod_ NG_n len_h bs_n : N)
  | NG_QSym_FAR (maxT maxS NG_n hl1 hl2 hlru : N) (asth : bool)
  | NG_cr_FAR (maxT maxS NG_n hl1 : N) (bszs : list nat) (mnc mod_ : nat)
  | RWL_mod_BQSym_FAR (maxT maxS bsz bmaxT hl1 hl2 hlru mnc mod_ rl1 rl2 : N)
  | CPS_LRU_BQSym_FAR (maxT maxS bsz bmaxT hl1 hl2 hlru cl1 cl2 cl3 : N)
  | RNGS_mod_BQSym_FAR (maxT maxS bsz bmaxT hl1 hl2 hlru mnc mod_ NG_n len_h bs_n : N)
  | Ext_CTL (arg : DeciderParameter).

  Definition decide_nonhalt_far7x (tm : TM) (arg : ExtDeciderParameter) : bool :=
  match arg with
  | RWL_mod_QSym_FAR maxT maxS hl1 hl2 hlru mnc mod_ rl1 rl2 =>
      let upd := TapeHistoryImpl.QSym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
      let tm1 := TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.map_TM tm upd in
      let cfg := {|
        Ctx_RWL_mod_QSym.CTLCtx.mnc := N_to_int mnc;
        Ctx_RWL_mod_QSym.CTLCtx.mod_ := N_to_int mod_;
        Ctx_RWL_mod_QSym.CTLCtx.len1 := N.to_nat rl1;
        Ctx_RWL_mod_QSym.CTLCtx.len2 := N.to_nat rl2;
        Ctx_RWL_mod_QSym.CTLCtx.maxS := N_to_int maxS;
        Ctx_RWL_mod_QSym.CTLCtx.is_s0 := fun '(a,b) => andb (DHTMFromTM.TMCtx.sym_eqb DHTMFromTM.TMCtx.s0 a) (Ctx_RNGS_mod_QSym.is_nil b);
      |} in
      FAR_RWL_mod_QSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | CPS_LRU_QSym_FAR maxT maxS hl1 hl2 hlru cl1 cl2 cl3 =>
      let upd := TapeHistoryImpl.QSym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
      let tm1 := TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.map_TM tm upd in
      let cfg := {|
        Ctx_CPS_LRU_QSym.CTLCtx.len1 := N.to_nat cl1;
        Ctx_CPS_LRU_QSym.CTLCtx.len2 := N.to_nat cl2;
        Ctx_CPS_LRU_QSym.CTLCtx.len3 := N.to_nat cl3;
        Ctx_CPS_LRU_QSym.CTLCtx.LRU_n := 0%nat;
        Ctx_CPS_LRU_QSym.CTLCtx.maxS := N_to_int maxS;
        Ctx_CPS_LRU_QSym.CTLCtx.is_s0 := fun '(a,b) => andb (DHTMFromTM.TMCtx.sym_eqb DHTMFromTM.TMCtx.s0 a) (Ctx_RNGS_mod_QSym.is_nil b);
      |} in
      FAR_CPS_LRU_QSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | CPS_LRU_BD_FAR maxT maxS bsz bmaxT len1 len2 =>
      let bsz := N.max 1 bsz in
      let tm1 := BlockTMFromDHTM.map_TM (N.to_nat bsz) bmaxT tm in
      let cfg := {|
        Ctx_CPS_LRU_BD.CTLCtx.len1 := N.to_nat len1;
        Ctx_CPS_LRU_BD.CTLCtx.len2 := N.to_nat len2;
        Ctx_CPS_LRU_BD.CTLCtx.maxS := N_to_int maxS;
        Ctx_CPS_LRU_BD.CTLCtx.is_s0 := fun ls => forallb (DHTMFromTM.TMCtx.sym_eqb DHTMFromTM.TMCtx.s0) ls;
      |} in
      FAR_CPS_LRU_BD.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | RNGS_mod_FAR maxT maxS bsz bmaxT mnc mod_ NG_n len_h bs_n =>
      let bsz := N.max 1 bsz in
      let tm1 := BlockTMFromDHTM.map_TM (N.to_nat bsz) bmaxT tm in
      let cfg := {|
        Ctx_RNGS_mod.CTLCtx.mnc := N_to_int mnc;
        Ctx_RNGS_mod.CTLCtx.mod_ := N_to_int mod_;
        Ctx_RNGS_mod.CTLCtx.NG_n := N.to_nat NG_n;
        Ctx_RNGS_mod.CTLCtx.len_h := N.to_nat len_h;
        Ctx_RNGS_mod.CTLCtx.bs_n := N.to_nat bs_n;
        Ctx_RNGS_mod.CTLCtx.maxS := N_to_int maxS;
        Ctx_RNGS_mod.CTLCtx.is_s0 := fun ls => forallb (DHTMFromTM.TMCtx.sym_eqb DHTMFromTM.TMCtx.s0) ls;
      |} in
      FAR_RNGS_mod.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | NG_QSym_FAR maxT maxS NG_n hl1 hl2 hlru asth =>
      if asth then
        let upd := TapeHistoryImpl.QSym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
        let tm1 := TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.map_TM tm upd in
        let cfg := {| Ctx_NG_QSym.CTLCtx.len := N.to_nat NG_n; Ctx_NG_QSym.CTLCtx.maxS := N_to_int maxS; |} in
        FAR_NG_QSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
      else
        let upd := TapeHistoryImpl.Sym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
        let tm1 := TapeHistoryImpl.ListSymTapeHistoryTMFromDHTM.map_TM tm upd in
        let cfg := {| Ctx_NG_Sym.CTLCtx.len := N.to_nat NG_n; Ctx_NG_Sym.CTLCtx.maxS := N_to_int maxS; |} in
        FAR_NG_Sym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | NG_cr_FAR maxT maxS NG_n hl1 bszs mnc mod_ =>
      let upd := TapeHistoryImpl.QSym_history_clear_if_repeat (N.to_nat hl1) bszs mnc mod_ in
      let tm1 := TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.map_TM tm upd in
      let cfg := {| Ctx_NG_QSym.CTLCtx.len := N.to_nat NG_n; Ctx_NG_QSym.CTLCtx.maxS := N_to_int maxS; |} in
      FAR_NG_QSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | RWL_mod_BQSym_FAR maxT maxS bsz bmaxT hl1 hl2 hlru mnc mod_ rl1 rl2 =>
      let bsz := N.max 1 bsz in
      let tm0 := BlockTMFromDHTM.map_TM (N.to_nat bsz) bmaxT tm in
      let upd := TH_Blk.QSym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
      let tm1 := TH_Blk.ListQSymTapeHistoryTMFromDHTM.map_TM tm0 upd in
      let cfg := {|
        Ctx_RWL_BQSym.CTLCtx.mnc := N_to_int mnc;
        Ctx_RWL_BQSym.CTLCtx.mod_ := N_to_int mod_;
        Ctx_RWL_BQSym.CTLCtx.len1 := N.to_nat rl1;
        Ctx_RWL_BQSym.CTLCtx.len2 := N.to_nat rl2;
        Ctx_RWL_BQSym.CTLCtx.maxS := N_to_int maxS;
        Ctx_RWL_BQSym.CTLCtx.is_s0 := bqsym_is_s0;
      |} in
      FAR_RWL_BQSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | CPS_LRU_BQSym_FAR maxT maxS bsz bmaxT hl1 hl2 hlru cl1 cl2 cl3 =>
      let bsz := N.max 1 bsz in
      let tm0 := BlockTMFromDHTM.map_TM (N.to_nat bsz) bmaxT tm in
      let upd := TH_Blk.QSym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
      let tm1 := TH_Blk.ListQSymTapeHistoryTMFromDHTM.map_TM tm0 upd in
      let cfg := {|
        Ctx_CPS_BQSym.CTLCtx.len1 := N.to_nat cl1;
        Ctx_CPS_BQSym.CTLCtx.len2 := N.to_nat cl2;
        Ctx_CPS_BQSym.CTLCtx.len3 := N.to_nat cl3;
        Ctx_CPS_BQSym.CTLCtx.LRU_n := 0%nat;
        Ctx_CPS_BQSym.CTLCtx.maxS := N_to_int maxS;
        Ctx_CPS_BQSym.CTLCtx.is_s0 := bqsym_is_s0;
      |} in
      FAR_CPS_BQSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | RNGS_mod_BQSym_FAR maxT maxS bsz bmaxT hl1 hl2 hlru mnc mod_ NG_n len_h bs_n =>
      let bsz := N.max 1 bsz in
      let tm0 := BlockTMFromDHTM.map_TM (N.to_nat bsz) bmaxT tm in
      let upd := TH_Blk.QSym_history_upd (N.to_nat hl1) (N.to_nat hl2) (N.to_nat hlru) in
      let tm1 := TH_Blk.ListQSymTapeHistoryTMFromDHTM.map_TM tm0 upd in
      let cfg := {|
        Ctx_RNGS_BQSym.CTLCtx.mnc := N_to_int mnc;
        Ctx_RNGS_BQSym.CTLCtx.mod_ := N_to_int mod_;
        Ctx_RNGS_BQSym.CTLCtx.NG_n := N.to_nat NG_n;
        Ctx_RNGS_BQSym.CTLCtx.len_h := N.to_nat len_h;
        Ctx_RNGS_BQSym.CTLCtx.bs_n := N.to_nat bs_n;
        Ctx_RNGS_BQSym.CTLCtx.maxS := N_to_int maxS;
        Ctx_RNGS_BQSym.CTLCtx.is_s0 := bqsym_is_s0;
      |} in
      FAR_RNGS_BQSym.FAR_decide_nonhalt tm1 cfg maxS maxT maxT
  | Ext_CTL a =>
      decide_nonhalt tm a
  end.

  Lemma prove_far7x_orig (tm : TM) (arg : ExtDeciderParameter) :
    decide_nonhalt_far7x tm arg = true -> ~ halts tm c0.
  Proof.
    rewrite halts_halts'. unfold decide_nonhalt_far7x. destruct arg; intro H.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_RWL_mod_QSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_RWL_mod_QSym.TM.halts_halts' in H1.
      eapply TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_CPS_LRU_QSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_CPS_LRU_QSym.TM.halts_halts' in H1.
      eapply TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_CPS_LRU_BD.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_CPS_LRU_BD.TM.halts_halts' in H1.
      eapply BlockTMFromDHTM.inv_map_nonhalt_c0. 2: apply H1. lia.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_RNGS_mod.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_RNGS_mod.TM.halts_halts' in H1.
      eapply BlockTMFromDHTM.inv_map_nonhalt_c0. 2: apply H1. lia.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      destruct asth.
      + epose proof (FAR_NG_QSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
        rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_NG_QSym.TM.halts_halts' in H1.
        eapply TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
      + epose proof (FAR_NG_Sym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
        rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_NG_Sym.TM.halts_halts' in H1.
        eapply TapeHistoryImpl.ListSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_NG_QSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_NG_QSym.TM.halts_halts' in H1.
      eapply TapeHistoryImpl.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_RWL_BQSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_RWL_BQSym.TM.halts_halts' in H1.
      eapply BlockTMFromDHTM.inv_map_nonhalt_c0. 2: {
        eapply TH_Blk.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
      } lia.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_CPS_BQSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_CPS_BQSym.TM.halts_halts' in H1.
      eapply BlockTMFromDHTM.inv_map_nonhalt_c0. 2: {
        eapply TH_Blk.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
      } lia.
    - apply DHTMFromTM.map_nonhalt. rewrite <- DHTMFromTM.DHTM.halts_halts'.
      epose proof (FAR_RNGS_BQSym.FAR_decide_nonhalt_spec _ _ _ _ _ H) as H1.
      rewrite DHTMFromTM.DHTM.halts_halts'. rewrite FAR_RNGS_BQSym.TM.halts_halts' in H1.
      eapply BlockTMFromDHTM.inv_map_nonhalt_c0. 2: {
        eapply TH_Blk.ListQSymTapeHistoryTMFromDHTM.inv_map_nonhalt_c0. apply H1.
      } lia.
    - exact (decide_nonhalt_spec tm arg H).
  Qed.

  Ltac check_mirror_id7_farx :=
    split;
    [intros q s Htr; destruct q, s; cbv in Htr |- *; congruence
    |intros q s w d q' Htr; destruct q, s; cbv in Htr |- *; inversion Htr; subst; reflexivity].

  Lemma prove_far7x_mir (tm tm_m : TM) (arg : ExtDeciderParameter) :
    Perm (flip tm) tm_m (fun q => q) ->
    decide_nonhalt_far7x tm_m arg = true ->
    ~ halts tm c0.
  Proof.
    intros HP Hdec Hh. apply flip_halts in Hh.
    apply (perm_nonhalt _ _ _ A tape0 HP (prove_far7x_orig tm_m arg Hdec)). exact Hh.
  Qed.
End FAR7X_Mod.

Export FAR7X_Mod.
