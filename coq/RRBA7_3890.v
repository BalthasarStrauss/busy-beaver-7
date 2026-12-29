(* RRBA7_3890.v — 5 machine-checked BB(7) RRBA proofs (shard 3890) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3890_00 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RD1LC_1LD0LE_1LA---_0RG1LB_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3890_01 : ~halts (TM_from_str "1RB1RA_0LC1RF_0RB1LD_1RA0LE_1LC0LF_0RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3890_02 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RA_1LE1LC_1LF0LD_1RC1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3890_03 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD1RG_1LE0RB_0LE1LF_0LA0LF_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3890_04 : ~halts (TM_from_str "1RB1RD_1RC0RB_1RD0RG_1RE1LF_0LD---_1LA0LD_0RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
