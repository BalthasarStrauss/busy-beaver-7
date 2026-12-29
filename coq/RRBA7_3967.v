(* RRBA7_3967.v — 5 machine-checked BB(7) RRBA proofs (shard 3967) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3967_00 : ~halts (TM_from_str "1RB---_1LC1RC_1RD1LC_1RF1RE_0LG0RD_1LG0RA_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3967_01 : ~halts (TM_from_str "1RB---_1LC1RE_1LG1LD_1RB1LB_0RA0RF_0LB1RG_0RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3967_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RG_0LF0LE_1RF0LG_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3967_03 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RA_0RB0LE_1LG1RF_1LD0LC_0LF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3967_04 : ~halts (TM_from_str "1RB---_1RC0RC_0LD1RG_1RE1LD_1RB0LF_0RE1LF_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
