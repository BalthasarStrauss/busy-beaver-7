(* RRBA7_4142.v — 5 machine-checked BB(7) RRBA proofs (shard 4142) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4142_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_0RA1LC_0RF1RA_0RB0RE_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4142_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RF0LD_0LE1LC_1LB1RC_1RA1RD_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4142_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LB_1RE0LG_1LF0RA_1LC0RD_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4142_03 : ~halts (TM_from_str "1RB1RE_1RC0RB_1RD0RG_1LA---_1LF1LF_1LA0LE_0RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4142_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_1LE1RB_1RD---_1RG0RB_1LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
