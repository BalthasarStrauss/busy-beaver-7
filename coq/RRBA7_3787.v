(* RRBA7_3787.v — 5 machine-checked BB(7) RRBA proofs (shard 3787) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3787_00 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LA1LA_1LF1RE_0RC0RD_0LE0LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3787_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RG_1RG1LE_0LC1LF_1LD0RE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3787_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LG_1LB0RD_1LF---_1LC1RA_0LB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3787_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_0LB1RF_0RD1RA_1LB---_0RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3787_04 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE---_0RF0RE_1RG0LD_0RC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
