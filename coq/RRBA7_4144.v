(* RRBA7_4144.v — 5 machine-checked BB(7) RRBA proofs (shard 4144) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4144_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RF_1RA1LE_0LA0LD_0RE1LD_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4144_01 : ~halts (TM_from_str "1RB---_0LC0RD_1RB1LC_1RE1LB_1RF0RG_1RG1LE_0RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4144_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RA0LD_0RB1LB_1RF1LG_1RC0RD_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4144_03 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RF_0LE0RF_1RB0LB_1LG0RD_0LB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4144_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1LE0LC_1RC0LC_0LC0RA_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
