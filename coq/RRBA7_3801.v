(* RRBA7_3801.v — 5 machine-checked BB(7) RRBA proofs (shard 3801) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3801_00 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0LC_0RE1RA_0LB1RF_0RG---_0LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3801_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RF1LD_0RE0LG_1LG1RF_1RB0RE_0LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3801_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF1LE_0RC0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3801_03 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0RF_1RF1LE_1LA0LD_0RE0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3801_04 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RE0LD_1LC1LA_1RF0RE_0LD1RC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
