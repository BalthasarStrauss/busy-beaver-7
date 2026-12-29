(* RRBA7_3919.v — 5 machine-checked BB(7) RRBA proofs (shard 3919) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3919_00 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_1RE1LC_0RC0RG_1LA0RE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3919_01 : ~halts (TM_from_str "1RB1RD_0RC1RC_1LA0RF_1RF1LE_0LB0LD_0RE0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3919_02 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1LE_0RC---_1LF0LB_1RG0LE_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3919_03 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD---_1RE1LF_0RF0LA_1LA0LD_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3919_04 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD0LG_1RA1LA_0RC0LF_---1LC_1RE1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
