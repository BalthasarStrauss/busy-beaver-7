(* RRBA7_3646.v — 5 machine-checked BB(7) RRBA proofs (shard 3646) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3646_00 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0RF_1RD0LE_0LF0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3646_01 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RG_0LD1RE_0LA---_1LA0RB_0RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3646_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE0LD_1LA1RC_0RB1RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3646_03 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD---_1RE1LD_0LD0RF_1RA1LE_0RE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3646_04 : ~halts (TM_from_str "1RB---_1LC0LD_0RD0LC_1LE0RF_0LB1RB_1RG1RA_0RE1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
