(* RRBA7_3879.v — 5 machine-checked BB(7) RRBA proofs (shard 3879) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3879_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LB_1RE0LC_0LF0RA_1RB1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3879_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RB_1RF0LE_1LA1LD_1LE0RD_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3879_02 : ~halts (TM_from_str "1RB---_0LC1RC_0RG1LD_1LE0LF_1RC0RF_1LA0LG_1RB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3879_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_0RE0RG_1LF0LA_1LB0LD_1LE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3879_04 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1RE1LA_0RF0RD_1LF1LD_1LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
