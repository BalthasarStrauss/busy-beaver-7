(* RRBA7_4075.v — 5 machine-checked BB(7) RRBA proofs (shard 4075) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4075_00 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LA1LA_1LF1RE_0RC0RD_0LE0LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4075_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RF_1LE---_1RF0LA_1LA1LE_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4075_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_1LE0RC_1RB0LB_1LB0RD_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4075_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LA_1LE0LB_0LA0LF_0LD0LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4075_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD0RA_0LE0RC_1LF1LF_1LG---_1RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
