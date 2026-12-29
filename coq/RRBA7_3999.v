(* RRBA7_3999.v — 5 machine-checked BB(7) RRBA proofs (shard 3999) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3999_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD0LC_1RB1LG_---1RA_1LA0RA_0LF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3999_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RA0LD_0RB1LB_1RF1LC_1RC1LA_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3999_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE1LD_0LC1LF_0RF0LA_1RG---_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3999_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_1RC0LA_0RF1RA_0LA0LE_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3999_04 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RD0LC_1LB1RE_1RA0RF_1LC0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
