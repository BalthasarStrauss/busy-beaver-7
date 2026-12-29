(* RRBA7_3995.v — 5 machine-checked BB(7) RRBA proofs (shard 3995) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3995_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF1LB_1LG0LD_1RD1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3995_01 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RC_1RE1RF_0LA0LF_0RG0RB_1LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3995_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA0LD_1LE---_0LF1RG_0RB0RD_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3995_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LD_1RA1RE_0LE1LC_1LC1RG_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3995_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_0RE0LG_1RA0LD_---0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
