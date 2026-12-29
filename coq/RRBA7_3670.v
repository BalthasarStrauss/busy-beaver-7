(* RRBA7_3670.v — 5 machine-checked BB(7) RRBA proofs (shard 3670) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3670_00 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD---_1RE0LD_1RF1RA_0RE1RG_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3670_01 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_1RG1RE_0RF0RD_1RA0LA_1LF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3670_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1LA_0RC0LE_1LC1LD_1LG0RF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3670_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LC1LA_1RF1LF_1RB0RG_1RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3670_04 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD0RG_1LE0LF_1RA0LF_1LD0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
