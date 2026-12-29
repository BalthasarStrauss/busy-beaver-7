(* RRBA7_3755.v — 5 machine-checked BB(7) RRBA proofs (shard 3755) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3755_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LC1LA_1LC1LF_0LG0RF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3755_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RD_1LE1RG_0LF0LB_1RC0RC_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3755_02 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0RF_1RD0LA_0LF0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3755_03 : ~halts (TM_from_str "1RB0LB_1RC0LB_0LD---_1RE1LD_1RG1RF_0RA0RE_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3755_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD0LC_1LA1RF_1RF0RG_0RD0RE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
