(* RRBA7_3990.v — 5 machine-checked BB(7) RRBA proofs (shard 3990) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3990_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LE_1RB0LC_1LF0RF_1LG0RD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3990_01 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE0LD_1RC1LG_1RA1RF_0RC---_0LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3990_02 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD1LB_1LA1LC_1RF0RE_---0RG_1RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3990_03 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1RA_1LF1LE_0RE0LC_0RA0LG_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3990_04 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LB1RF_0LE---_1LB0RG_1RE1RA_1LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
