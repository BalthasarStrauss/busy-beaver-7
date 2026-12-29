(* RRBA7_3792.v — 5 machine-checked BB(7) RRBA proofs (shard 3792) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3792_00 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RA_---0RA_0LF0LE_0RD0LG_1LF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3792_01 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1LB_1LE0RF_1RF0LE_0RB1LE_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3792_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LC1LA_1LF0RC_1LG0RF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3792_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD0LC_0RE1RC_0LB1RA_0LF0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3792_04 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LC0LD_0RE1LA_1RF0RG_---0RB_0LC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
