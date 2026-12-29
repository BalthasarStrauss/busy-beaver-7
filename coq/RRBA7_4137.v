(* RRBA7_4137.v — 5 machine-checked BB(7) RRBA proofs (shard 4137) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4137_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0LE_1LD1LA_1RE0RF_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4137_01 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LE1RD_1RF1LA_1LD0LB_1RC0RF_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4137_02 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LE1RD_1RF1LA_1LD0LB_1RC0RF_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4137_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LD0RC_1LA1LF_0RB1LC_0LG0RE_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4137_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RC_1RF0LE_0LA0RB_0RF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
