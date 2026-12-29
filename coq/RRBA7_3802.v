(* RRBA7_3802.v — 5 machine-checked BB(7) RRBA proofs (shard 3802) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3802_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RF0LD_1LE---_0LB0LF_0RD0RA_1LB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3802_01 : ~halts (TM_from_str "1RB0RE_1LC1LE_---1LD_1RB0LF_1LF1RA_0LA0LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3802_02 : ~halts (TM_from_str "1RB0RF_0RC---_1LC1RD_0RE1RE_1LG0LA_1LB0LE_1LF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3802_03 : ~halts (TM_from_str "1RB1LA_1RC1RA_0RD0RD_1RE0LF_1RF1RG_1LD1LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3802_04 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LA_1RE1RA_1LD1RF_1LD0RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
