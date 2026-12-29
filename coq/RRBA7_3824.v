(* RRBA7_3824.v — 5 machine-checked BB(7) RRBA proofs (shard 3824) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3824_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RA_0LE---_1LE0LF_0LA1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3824_01 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1LA---_1LE0LF_1RF1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3824_02 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LC_0RE1RA_0LF1RG_1LC0RD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3824_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1RA_0LB1RF_0RG1RG_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3824_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_0RB0LB_0LF1RD_1RF0RC_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
