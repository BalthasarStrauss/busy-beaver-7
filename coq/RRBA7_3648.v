(* RRBA7_3648.v — 5 machine-checked BB(7) RRBA proofs (shard 3648) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3648_00 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD1RC_0LA1RF_0LB0RB_0LE0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3648_01 : ~halts (TM_from_str "1RB1RA_0LC1RF_0RB1LD_1RA0LE_1LC1RB_0RA0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3648_02 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0RD_1RE0LG_1RF---_1LA0RF_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3648_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LF_1LA0LF_0RD0RD_1LD1RG_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3648_04 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RD0LC_0RE1RA_0LB1RF_0RG---_0LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
