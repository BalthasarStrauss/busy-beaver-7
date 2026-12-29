(* RRBA7_3924.v — 5 machine-checked BB(7) RRBA proofs (shard 3924) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3924_00 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RF_0LA0RA_1RA0LB_1RG0LA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3924_01 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0RD_0RB1LA_0LF1LG_1RG0RC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3924_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RF_0LE0RD_0LA1LE_1RG0RG_1LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3924_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1RE1LD_1LA0LC_0LB1LD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3924_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RA_1LE---_1LF1LE_0RB0LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
