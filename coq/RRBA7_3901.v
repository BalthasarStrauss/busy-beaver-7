(* RRBA7_3901.v — 5 machine-checked BB(7) RRBA proofs (shard 3901) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3901_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0RG1LE_1LC0RC_0RG1RA_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3901_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LF_1LA0RG_1LC1LG_1RB1LC_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3901_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA---_1LA1LG_1LE1RB_0LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3901_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_1RF0LA_1LD1RD_1RE0RG_0LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3901_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RF_---1LA_0LA0LG_0RB1LD_1LF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
