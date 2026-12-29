(* RRBA7_3874.v — 5 machine-checked BB(7) RRBA proofs (shard 3874) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3874_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD1RG_1LE1LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3874_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RF_0LE0RB_0LC1LF_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3874_02 : ~halts (TM_from_str "1RB0RG_0RC---_1LB1RD_0RE1RE_1LF0LA_1LG0LD_0LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3874_03 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0LC_1RB1LG_---1RF_0RA1LB_0LC1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3874_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB0LC_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
