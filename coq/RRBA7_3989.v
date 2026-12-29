(* RRBA7_3989.v — 5 machine-checked BB(7) RRBA proofs (shard 3989) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3989_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD0LC_0LB1RF_0RD1RA_1RA0RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3989_01 : ~halts (TM_from_str "1RB0LG_1LC0LB_0LA1LD_1RE1LE_1RF0RE_1LB1LC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3989_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0RB_1LA1LE_1RD0RF_0LE1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3989_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RA_0RE---_1LF0LA_1RF0LA_1LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3989_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RA_1RE0LB_0RF0RE_0LC1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
