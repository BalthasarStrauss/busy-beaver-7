(* RRBA7_3666.v — 5 machine-checked BB(7) RRBA proofs (shard 3666) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3666_00 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RF_1LE---_1RA0LF_0LG0LC_0RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3666_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_1LA0LF_0RD0RA_1LD---_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3666_02 : ~halts (TM_from_str "1RB1RE_1RC---_0RD1RG_1RE0RB_1LF0RG_0LF0LA_0RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3666_03 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RG_0LE0LE_1RA0LC_0RE1LA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3666_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0RD0LE_1LF1LD_1RB1LA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
