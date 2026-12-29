(* RRBA7_3687.v — 5 machine-checked BB(7) RRBA proofs (shard 3687) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3687_00 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RB_1RF0LE_1LA1LD_0LD0RD_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3687_01 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA0RD_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3687_02 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RB_1LE1RB_0RD1LF_1LG---_0LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3687_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA1LE_1LF0RC_1LB0LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3687_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD---_1RE1LD_0LD0RA_0RE1RG_1RD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
