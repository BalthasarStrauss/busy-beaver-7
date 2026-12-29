(* RRBA7_4087.v — 5 machine-checked BB(7) RRBA proofs (shard 4087) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4087_00 : ~halts (TM_from_str "1RB1RF_0LC1LA_0LE1LD_1LC0LB_0RA1RD_0RG0RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4087_01 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RD1LB_1RE0LA_1RG1RF_0RA0LF_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4087_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LC_1LE0RA_1RA1LC_0RG0RB_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4087_03 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1RE1LC_---0RA_1LC0RG_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4087_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0LF0LE_0RE1LF_1RG0LD_0RE1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
