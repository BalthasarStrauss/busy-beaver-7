(* RRBA7_3866.v — 5 machine-checked BB(7) RRBA proofs (shard 3866) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3866_00 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LG1LD_1LE1LC_0LF0RA_1LB---_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3866_01 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0RE0LF_1LF0LC_1RA0LC_1LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3866_02 : ~halts (TM_from_str "1RB---_0LC1RD_1RA0LD_1LB1RE_1LC0RF_0RC0RG_1RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3866_03 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB1LF_0RF0LG_1LG1RC_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3866_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1RA_0LB1RF_0RG1RG_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
