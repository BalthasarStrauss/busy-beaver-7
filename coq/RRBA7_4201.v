(* RRBA7_4201.v — 4 machine-checked BB(7) RRBA proofs (shard 4201) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_2k mir=False *)
Lemma rrba_4201_00 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1LC_0LE0RF_---0LF_1RA1LG_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_2k mir=False *)
Lemma rrba_4201_01 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LG0RD_1RA1LE_0RF0LA_0RB1RF_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_2k mir=False *)
Lemma rrba_4201_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD1RC_1LE1LD_0LF0RA_---0LA_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_2k mir=False *)
Lemma rrba_4201_03 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1LC_0LG0RA_0RF0LB_0RC1RF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
