(* RRBA7_4094.v — 5 machine-checked BB(7) RRBA proofs (shard 4094) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4094_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0RG_1RE1RD_0LF1RC_1LA0LC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4094_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LG_0RD0LE_1LF1LD_1RB1LA_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4094_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LG_---0LE_1LG0LF_1LG1RC_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4094_03 : ~halts (TM_from_str "1RB0LC_1RC1LA_0LD0RF_1LB1RE_0RC---_0RG1RD_1RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4094_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RA_0RE1LC_0RC0LF_1LG---_0LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
