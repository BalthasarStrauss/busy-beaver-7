(* RRBA7_4009.v — 5 machine-checked BB(7) RRBA proofs (shard 4009) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4009_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB1LG_0RE0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4009_01 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RF_0LF0LB_1RD0LE_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4009_02 : ~halts (TM_from_str "1RB0RD_0LC0RD_0LG1LD_1RA0LE_1LF---_1LC0LC_0RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4009_03 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LB_0RE0LC_1RF1RA_1LG0RF_1LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4009_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_1RC0LF_---1RA_1LG1RB_0LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
