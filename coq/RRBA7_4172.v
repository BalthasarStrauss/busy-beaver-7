(* RRBA7_4172.v — 5 machine-checked BB(7) RRBA proofs (shard 4172) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4172_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RB_1LE1RG_1LF0LD_1RC1RD_0LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4172_01 : ~halts (TM_from_str "1RB---_0LC0RA_0LF1RD_0RE1RG_1LC1RE_1RA0LB_0LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4172_02 : ~halts (TM_from_str "1RB---_0LC1LB_0LE1LD_0LB0RF_1RF0RA_1LG0RG_1RC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4172_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1RD_0RF0RE_1LF1LB_1LG0LA_1LB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4172_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_1LE0LD_1RC1LF_1RG1RD_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
