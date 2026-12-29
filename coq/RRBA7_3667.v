(* RRBA7_3667.v — 5 machine-checked BB(7) RRBA proofs (shard 3667) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3667_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_1RF0LE_0RA---_1RB0RD_0LC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3667_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE0LD_1LC0LG_1RB1LC_1RA0RF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3667_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_0LC1LA_1RF1LG_1RB1RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3667_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RB1LA_0RF1RB_1LG0LA_1LF0RC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3667_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1RG_0LD1LE_1RA0LF_1LA0LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
