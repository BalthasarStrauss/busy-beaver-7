(* RRBA7_4135.v — 5 machine-checked BB(7) RRBA proofs (shard 4135) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4135_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RD_0LA1RF_0RB1LE_1RG0LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4135_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD0RE_1RE0LD_1RF---_1LA1RA_0LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4135_02 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD0RC_1RE1LF_0LB0RG_0LD1LA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4135_03 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD1RF_0LF0LB_0RC0LE_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4135_04 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1RC_1LA0LD_1RF0RB_1RD1RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
