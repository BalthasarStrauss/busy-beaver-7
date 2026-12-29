(* RRBA7_3917.v — 5 machine-checked BB(7) RRBA proofs (shard 3917) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3917_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1LE0LG_0LA1LF_0RD0RA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3917_01 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_0LE1RB_1LB0LF_1LD0LG_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3917_02 : ~halts (TM_from_str "1RB1LE_1RC1RE_0LD0LF_1LG1LE_0LC0LA_0LA0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3917_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA---_1LG1LF_1LG0LA_0RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3917_04 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1LA0LB_0RF1LG_1RB0LC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
