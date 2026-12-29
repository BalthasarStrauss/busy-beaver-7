(* RRBA7_4190.v — 5 machine-checked BB(7) RRBA proofs (shard 4190) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4190_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1LB0RD_1RG1RF_0RD1RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4190_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RD0LC_0RE0RD_0LF0RF_1LA1RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4190_02 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RA1LC_---1LB_0LA1RF_0RG0RF_0LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4190_03 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LE---_1LA1LE_0RG1RB_0LG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4190_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0RA_0LE---_1LB0LE_1RA1RC_1LB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
