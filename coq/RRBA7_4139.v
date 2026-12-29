(* RRBA7_4139.v — 5 machine-checked BB(7) RRBA proofs (shard 4139) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4139_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA0LD_1LE---_0LB0LG_1RF0RB_0LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4139_01 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_1LF1RE_0RG0RD_0LA1LC_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4139_02 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RG_1RF0LE_0RF1RC_0LC0RA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4139_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RF_1LE0RB_1RF1RF_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4139_04 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB1RE_1LB1LC_0RG1RF_0LG---_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
