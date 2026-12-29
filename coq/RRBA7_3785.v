(* RRBA7_3785.v — 5 machine-checked BB(7) RRBA proofs (shard 3785) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3785_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RD_1LA0LE_0RB0LF_0LB0RC_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3785_01 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RA_1RG0LE_1LB0LF_1LD1RF_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3785_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0RG---_1RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3785_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF1RD_1LA1LE_---1LB_0RA0LD_0RC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3785_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LE_0RF0RD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
