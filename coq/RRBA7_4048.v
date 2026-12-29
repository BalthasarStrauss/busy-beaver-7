(* RRBA7_4048.v — 5 machine-checked BB(7) RRBA proofs (shard 4048) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4048_00 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE1RA_1LC0RF_1LD1RB_1RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4048_01 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RB_1LE0LD_0RB1LC_1LG0RA_0RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4048_02 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LA0LD_1RE0LG_1LB0RB_0LD0RE_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4048_03 : ~halts (TM_from_str "1RB0LA_0RC0RB_1RD0LE_1LE1RB_1RF1LE_1RG1LA_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4048_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LB_0RF---_0RB0RB_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
