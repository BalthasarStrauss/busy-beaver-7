(* RRBA7_3963.v — 5 machine-checked BB(7) RRBA proofs (shard 3963) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3963_00 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1LA_---0LE_1LA0LF_1LA1RC_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3963_01 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD1LF_1LE0RF_---0LC_1LG1RE_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3963_02 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RG_1LE0LD_1LF0RG_1RC0LB_0RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3963_03 : ~halts (TM_from_str "1RB1RC_0LA1LC_1RD0RA_0LE1LE_1LF1LD_1RC1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3963_04 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE0RD_0RA0LB_1RG1RF_1RE---_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
