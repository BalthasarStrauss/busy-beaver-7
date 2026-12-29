(* RRBA7_4133.v — 5 machine-checked BB(7) RRBA proofs (shard 4133) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4133_00 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE1LD_0LB1LG_1LB1RA_1RE0RD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4133_01 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_1LE1LD_1RA1LF_1RG0LD_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4133_02 : ~halts (TM_from_str "1RB0RF_1RC1RB_0LD0RA_1LG1LE_---1LA_1LC0LD_0LA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4133_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LA1LD_1LE---_0LF0LB_0RA1RD_1RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4133_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1LE1LA_0RD0LG_0RB0RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
