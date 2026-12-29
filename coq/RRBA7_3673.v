(* RRBA7_3673.v — 5 machine-checked BB(7) RRBA proofs (shard 3673) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3673_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_1RE1LE_1LB1LF_---1RG_1LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3673_01 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0LA_1RE1RG_1RF1RG_0LD0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3673_02 : ~halts (TM_from_str "1RB---_0RC0LG_1LC1RD_1RF0RE_1LG1LB_1LE1LC_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3673_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1RE1LA_0RF0RD_1LF1LD_1LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3673_04 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RA_---0RA_0LF0LE_0RD0LG_1LF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
