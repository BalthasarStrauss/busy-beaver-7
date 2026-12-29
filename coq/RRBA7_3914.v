(* RRBA7_3914.v — 5 machine-checked BB(7) RRBA proofs (shard 3914) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3914_00 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD1RA_1RE0LD_0RF1RF_0LC1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3914_01 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_1RE0LB_0RB1LF_1RE1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3914_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB0LC_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3914_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_1LD1LE_0LB0LF_1RA0LB_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3914_04 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0LC_0LE1RA_1LG1RF_0RE0RF_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
