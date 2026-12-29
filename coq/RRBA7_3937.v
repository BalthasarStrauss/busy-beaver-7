(* RRBA7_3937.v — 5 machine-checked BB(7) RRBA proofs (shard 3937) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3937_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LE0LD_0RB0LC_1RE1RA_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3937_01 : ~halts (TM_from_str "1RB---_1RC1LD_1RD1LF_1LE1RG_0RC0LC_0LG1RE_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3937_02 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_0RC0LE_1LB0LF_0LG1RC_1RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3937_03 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_1RG0LE_1LB0LF_0RG1RC_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3937_04 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1RF_1LC0RG_1RC1LE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
