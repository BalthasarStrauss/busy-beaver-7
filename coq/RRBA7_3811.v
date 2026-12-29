(* RRBA7_3811.v — 5 machine-checked BB(7) RRBA proofs (shard 3811) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3811_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE1RD_1LA1LE_1RG0RF_0LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3811_01 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LB0RG_1LE---_0LA0LF_1RG1LE_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3811_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LC_0RE1RA_0LF1RG_1LC---_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3811_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1LC_0RE0LF_1RA0LD_0LC1LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3811_04 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LA1LD_0LE0LG_1RC---_1LG1RA_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
