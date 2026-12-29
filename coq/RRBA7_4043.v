(* RRBA7_4043.v — 5 machine-checked BB(7) RRBA proofs (shard 4043) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4043_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB0LD_1LE1RB_0LB0LF_1LG---_1LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4043_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_---1LD_1LE0LD_0RF0RE_0LG1RF_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4043_02 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0LG_0LE0LG_1RA0RF_1RB---_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4043_03 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LD1LC_1LA0LF_1RB0RF_1LB0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4043_04 : ~halts (TM_from_str "1RB1RE_0LC0RD_1RA0LD_1LC1LB_0RF0RG_0RB1RE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
