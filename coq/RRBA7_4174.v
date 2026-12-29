(* RRBA7_4174.v — 5 machine-checked BB(7) RRBA proofs (shard 4174) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4174_00 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_1RE0RB_0RC0RD_1LG1LF_0RC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4174_01 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LE1RC_1LF0LG_1LG1RE_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4174_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LC1LD_0LF0LE_0RA1LA_1RG1LG_0LD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4174_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0LD0LE_1LG1LF_0LB0RB_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4174_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1RE1RB_1RF0LG_0LG0RA_0LB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
