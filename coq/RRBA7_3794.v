(* RRBA7_3794.v — 5 machine-checked BB(7) RRBA proofs (shard 3794) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3794_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD1RG_1RD0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3794_01 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD---_1RE0LD_1RF1RA_0RE1LG_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3794_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0LE0RG_1RA0RF_1LB0RD_0LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3794_03 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA---_0RF0RC_1LF0RB_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3794_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA1LD_1RB0LF_1LF1RA_0LA0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
