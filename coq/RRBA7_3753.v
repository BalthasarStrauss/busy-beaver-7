(* RRBA7_3753.v — 5 machine-checked BB(7) RRBA proofs (shard 3753) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3753_00 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA---_1RF1RF_1RG1RC_0RB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3753_01 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD---_1RE0LD_1RF1RG_0RE0RA_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3753_02 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1RB0LG_0RD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3753_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_0LA0RA_1RF0RG_0RD0RD_0LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3753_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE1RD_1LC0RD_1RB0LF_0LB0LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
