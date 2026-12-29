(* RRBA7_3706.v — 5 machine-checked BB(7) RRBA proofs (shard 3706) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3706_00 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RG_1RF0LE_1RD0LD_0LA0RA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3706_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RD_1LA0RF_0RF0LD_0LD---_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3706_02 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RD1RA_1LE0RC_1LF0LD_0LG0LD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3706_03 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LG1RA_1RE0RG_1LF---_1RB1LC_1RF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3706_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0RD_1RB1LE_0LF1LG_1LD0LF_1RG1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
