(* RRBA7_3977.v — 5 machine-checked BB(7) RRBA proofs (shard 3977) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3977_00 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD1RA_1RE0LD_0RF1LB_0LC1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3977_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_0RE0LB_0RB1LF_1RE1RA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3977_02 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1LC_0RE1RA_1LE1LF_0LC---_1LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3977_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB0LC_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3977_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1LE0LB_1LF1RA_1LA---_0LG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
