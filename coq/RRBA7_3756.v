(* RRBA7_3756.v — 5 machine-checked BB(7) RRBA proofs (shard 3756) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3756_00 : ~halts (TM_from_str "1RB0RB_0LC0RC_0RG1LD_0LE1LC_0RF0LD_1LG---_1RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3756_01 : ~halts (TM_from_str "1RB0RE_0LC0RA_---0LD_1LE1RG_1LF0LD_1RC1LD_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3756_02 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA0RE_1LB1RD_0RC0RF_1RG---_1LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3756_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0RE0LC_1LG0RA_0LE0LB_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3756_04 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1RF_1LE1RE_1RD0LA_1RG---_1RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
