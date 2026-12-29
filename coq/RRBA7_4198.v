(* RRBA7_4198.v — 5 machine-checked BB(7) RRBA proofs (shard 4198) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4198_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_1LE1RB_1RD---_1RG0RB_1LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4198_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1RE1LC_0RA---_0RG1RD_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4198_02 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0LF0LE_0RE1LF_1RG0LD_0RE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4198_03 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RA_0RE0LG_1LF0RG_0LD0RC_0LA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4198_04 : ~halts (TM_from_str "1RB1RF_1RC0RE_0RD0RA_0LE---_0LA1LA_1LF0LG_0RD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
