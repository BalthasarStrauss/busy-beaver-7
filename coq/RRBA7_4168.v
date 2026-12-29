(* RRBA7_4168.v — 5 machine-checked BB(7) RRBA proofs (shard 4168) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4168_00 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD0RF_1LE1RA_1LA0LB_1RG0RC_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4168_01 : ~halts (TM_from_str "1RB1RC_1LA1LF_1RG0LD_0LE1LD_0LB0RD_1LA0RA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4168_02 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1LE_0RG1RC_0LD0LF_1RA1LC_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4168_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LB0RD_1RE1LC_---0RF_0RG1RA_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4168_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LB_0RE1RB_0LF0RB_0LG0RD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
