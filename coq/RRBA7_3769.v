(* RRBA7_3769.v — 5 machine-checked BB(7) RRBA proofs (shard 3769) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3769_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0LA_0LF1RE_0LD0RA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3769_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_1LE0LA_1RC0LE_0RG1RE_0LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3769_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1RC_0LE0LA_0RF1LF_0RG1LD_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3769_03 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RA_1LF0LE_0LC0RE_0RB0LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3769_04 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1RE0RA_0LF1LC_1RC0LG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
