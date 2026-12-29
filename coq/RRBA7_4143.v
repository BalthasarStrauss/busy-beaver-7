(* RRBA7_4143.v — 5 machine-checked BB(7) RRBA proofs (shard 4143) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4143_00 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0RG_1LE---_1LA0LF_1LE1LE_0RE0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4143_01 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD1RB_1RE1RB_1RF---_0LG0RD_0LA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4143_02 : ~halts (TM_from_str "1RB1RF_1RC1RB_0LD0RA_1LE0RC_1LF1LA_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4143_03 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RA_0LE0RD_1RB1LF_1RD0LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4143_04 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD---_1LE0RB_0LE1RF_1LG0RD_1LA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
