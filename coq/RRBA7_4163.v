(* RRBA7_4163.v — 5 machine-checked BB(7) RRBA proofs (shard 4163) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4163_00 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RE1RD_0LE0RC_1LA1RF_0RG0LD_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4163_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD0RA_1RF1LE_0LF0LD_1RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4163_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB---_0LB0RA_0RG1RC_1RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4163_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RG_0LA---_0LF1LF_1LA0LD_0RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4163_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RE_1LA0LF_0RD0RD_1LD---_1RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
