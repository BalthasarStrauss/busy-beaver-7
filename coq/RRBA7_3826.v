(* RRBA7_3826.v — 5 machine-checked BB(7) RRBA proofs (shard 3826) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3826_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LE_0RF0RC_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3826_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_0RE0RG_0RA0LF_1RA1LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3826_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD1LF_1LA0LE_1RD0RE_1LG1RB_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3826_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_1LE0LB_0LG1LF_1RE0LA_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3826_04 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD0RE_0LE0RG_1LC1LF_1LD---_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
