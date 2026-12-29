(* RRBA7_3931.v — 5 machine-checked BB(7) RRBA proofs (shard 3931) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3931_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD1LD_0LE0LA_1RA---_0RG0RC_0RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3931_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0LA---_1RA0LF_1LA1RD_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3931_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LG_0RD0LF_0RE0LB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3931_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0LG0RE_1LA0RF_1LD0RB_0LG1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3931_04 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LE1RB_1LB0LF_1LD1LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
