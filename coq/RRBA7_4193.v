(* RRBA7_4193.v — 5 machine-checked BB(7) RRBA proofs (shard 4193) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4193_00 : ~halts (TM_from_str "1RB1LF_0LC0RC_0RF1RD_1RE0RG_1RF1LE_0LE0RA_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4193_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA0LD_1LE0LG_0LF0RD_0RB0RD_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4193_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1LA1LC_1RF0RE_1RB0LG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4193_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA0RG_0LE0RA_1LD0RF_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4193_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RC_0LB0RG_1LF---_0LB0LA_0RF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
