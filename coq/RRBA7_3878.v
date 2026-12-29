(* RRBA7_3878.v — 5 machine-checked BB(7) RRBA proofs (shard 3878) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3878_00 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RG1LD_1LE0RA_1LF---_1LC1RA_0LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3878_01 : ~halts (TM_from_str "1RB1RB_0RC1LB_1RD1RE_1LE1RG_0LA0LF_1LC0LC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3878_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LB1LD_1LE1RE_0RA0LD_1RG0LG_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3878_03 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LB0RG_1LE---_0LA0LF_1RG1LE_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3878_04 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD---_1RE1LF_0RF0LA_1LA0LD_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
