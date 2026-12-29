(* RRBA7_3965.v — 5 machine-checked BB(7) RRBA proofs (shard 3965) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3965_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LB_1RE0LC_0LF0RA_1LA1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3965_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RE1LC_1RA0RF_1RD0RD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3965_02 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_0LE---_0RA1LF_1RA0LG_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3965_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_0LE1RB_1RA---_1RG0RB_1LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3965_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF1LD_0RE---_1RB0LB_0LG0LE_1RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
