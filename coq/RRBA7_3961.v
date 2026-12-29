(* RRBA7_3961.v — 5 machine-checked BB(7) RRBA proofs (shard 3961) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3961_00 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0LE_1RB1RE_0LF0RB_---1LA_0RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3961_01 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RD_0LA---_1RF0LG_1RB1RE_1LA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3961_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RG_0LA---_0LF1LD_1LA0LD_0RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3961_03 : ~halts (TM_from_str "1RB1LE_1LC0LG_1LD1LB_1RE0LC_0LA0RF_1RB1RE_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3961_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_1LG0RD_1LD---_0RE1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
