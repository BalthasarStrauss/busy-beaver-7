(* RRBA7_4028.v — 5 machine-checked BB(7) RRBA proofs (shard 4028) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4028_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LE1LD_0LC0RE_0RF0LD_0RA0LG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4028_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RA_1RE1LC_0LF0RA_1RC0RG_1RF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4028_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE0LF_0RF0RB_0RD0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4028_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1LE_1RE1LC_0RF1RA_1LC1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4028_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RA_1LE0RF_0LA1LA_0RD0LF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
