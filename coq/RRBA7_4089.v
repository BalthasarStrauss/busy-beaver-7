(* RRBA7_4089.v — 5 machine-checked BB(7) RRBA proofs (shard 4089) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4089_00 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD0RF_1LE1RF_1RA0LF_0LB0LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4089_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_0RE0LD_0LF1LG_1LC0RG_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4089_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD---_1RA1LE_1LG1LF_1LG0LD_0RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4089_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD0LE_1LE0RE_0LF1RC_1RA0LE_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4089_04 : ~halts (TM_from_str "1RB---_0LC0RB_1RG1LD_0LE1LA_1LF0LB_1LB1RG_0RF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
