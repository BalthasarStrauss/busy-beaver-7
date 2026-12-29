(* RRBA7_4080.v — 5 machine-checked BB(7) RRBA proofs (shard 4080) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4080_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LE0LF_1RB1RA_1LB0LG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4080_01 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE---_1RF0LG_0RA0RE_0LE1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4080_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RE_1RF1LC_1RG0LD_0LB0RE_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4080_03 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1LC_0RB0LB_0RF---_0RB1LG_1RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4080_04 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE0LB_1LA0LC_1LG1RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
