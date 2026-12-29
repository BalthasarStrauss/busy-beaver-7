(* RRBA7_3777.v — 5 machine-checked BB(7) RRBA proofs (shard 3777) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3777_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LD1LE_1RA0LF_1LA0LE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3777_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0RA_0LE---_1LF1LG_1LF0LE_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3777_02 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LA0LD_0RB1RB_0LG0RF_1RE1RD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3777_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1RG_0RF0RD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3777_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1RE0LD_0LF0RA_1RD1LD_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
