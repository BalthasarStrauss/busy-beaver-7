(* RRBA7_3812.v — 5 machine-checked BB(7) RRBA proofs (shard 3812) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3812_00 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RF_0RA1LE_0LC1LE_1RA0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3812_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_0LE---_1LF0RD_0LA1LA_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3812_02 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD---_1RA0LE_1RF1LA_1RG0RG_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3812_03 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE1LD_1LA0LG_0RA1LF_1RA---_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3812_04 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RF_1LE1RE_1RF0LA_0LA0RG_1LB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
