(* RRBA7_4088.v — 5 machine-checked BB(7) RRBA proofs (shard 4088) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4088_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0LG_1LE0RC_1RA0LC_0RA---_1LG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4088_01 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD1LD_1LE1LC_1RF1LG_1RC0RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4088_02 : ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0LC_0RE1RA_0LF1RG_1LC0RD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4088_03 : ~halts (TM_from_str "1RB1RF_1RC1RB_0LD0RA_0LB1LE_1LF1LA_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4088_04 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0RC_0RE0LE_1LF1RC_1RA0LF_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
