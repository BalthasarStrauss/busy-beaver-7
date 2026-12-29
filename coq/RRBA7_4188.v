(* RRBA7_4188.v — 5 machine-checked BB(7) RRBA proofs (shard 4188) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4188_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1LE1LE_1RB0LG_0RB0RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4188_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RD_1LF1RE_---0LB_1RG0RB_1LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4188_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF0LA_1LA---_0RB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4188_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE0RD_0RB1LC_1RG0LA_1RC1LB_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4188_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_1LE---_1LB0LG_0LF0RA_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
