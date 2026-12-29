(* RRBA7_4012.v — 5 machine-checked BB(7) RRBA proofs (shard 4012) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4012_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LB_1RE0LB_1RA0RE_0RC0RC_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4012_01 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RF_0RA1RE_0LC1LE_1RA0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4012_02 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RE_0LG0LC_1RA---_1RD0LD_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4012_03 : ~halts (TM_from_str "1RB0RF_1RC1LG_1RD---_1RE0RD_1LA1RA_1LC1LE_1LD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4012_04 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD0LD_0LE0RE_1RA0LB_1LC1RC_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
