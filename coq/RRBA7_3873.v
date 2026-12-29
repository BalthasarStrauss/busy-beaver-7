(* RRBA7_3873.v — 5 machine-checked BB(7) RRBA proofs (shard 3873) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3873_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0RF_0LE0RB_1RD1LF_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3873_01 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA0LG_1RF1RA_1RB1LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3873_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RE0LD_1RC0LD_1LG1RF_1RG0RA_0LA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3873_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA1LD_1LB0LC_1RG0LC_0RA1LB_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3873_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0RD_1RG0LE_1RF0LG_0RC---_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
