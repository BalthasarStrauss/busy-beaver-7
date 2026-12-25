(* RRBA7_485.v — 5 machine-checked BB(7) RRBA proofs (shard 485) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_485_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RD0RA_0LB1LB_0RG1RF_0LA0RF_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_485_01 : ~halts (TM_from_str "1RB1RA_0RC---_1LC0RD_1RE0LA_1LF1RD_1LG0LF_1RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_485_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LD_0LE0LF_1LC0RF_1RA0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_485_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LA_1LF1LG_0LC0RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_485_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RD_0RB1LE_1LF1LA_0RC0LB_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
