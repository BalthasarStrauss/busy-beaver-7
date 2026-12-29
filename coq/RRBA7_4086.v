(* RRBA7_4086.v — 5 machine-checked BB(7) RRBA proofs (shard 4086) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4086_00 : ~halts (TM_from_str "1RB1RC_1LC---_0RD0LC_1RE1RC_0LG1RF_1RA0LA_1RF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4086_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0RA0RG_0LC0RF_0LE0RB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4086_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LD0RF_0LF1LE_1LA0LD_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4086_03 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_1RF1RA_1LB1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4086_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0LD_0LC1LE_0LB1RF_1RB1LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
