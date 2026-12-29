(* RRBA7_4095.v — 5 machine-checked BB(7) RRBA proofs (shard 4095) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4095_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LE_1RE1LF_0LD0LG_1LA0RF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4095_01 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RD0LB_0RC1RE_1RF0RG_1RB0RA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4095_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LF_0RD1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4095_03 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0LD_1LE0LA_0RE0RF_1RG1RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4095_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1LF0LE_1RG1LD_1LE---_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
