(* RRBA7_617.v — 5 machine-checked BB(7) RRBA proofs (shard 617) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_617_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LC1RD_1LE---_1LF0LE_0RA0LG_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_617_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LC1RA_0RB0LE_1RF0RE_0RG---_1RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_617_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0LG_1LA0LE_1LC1LF_1RF0RE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_617_03 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RD_1RF1LE_1LD0LE_---0RG_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_617_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RG1LD_0LE0RE_1RA0LF_0LC1LG_0RD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
