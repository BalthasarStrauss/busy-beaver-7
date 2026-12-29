(* RRBA7_3953.v — 5 machine-checked BB(7) RRBA proofs (shard 3953) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3953_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LG1LD_1LA0LG_1LD0RF_0LG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3953_01 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0RC_1RE0RE_0RF1RB_1LA1RG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3953_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LG_0RE0LG_0RA0LF_1RA1LE_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3953_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LC_1RE0LA_1RF0LG_0RA0RB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3953_04 : ~halts (TM_from_str "1RB0LD_0RC0RD_1RD0RG_1RE0RC_1LF1RD_1LA0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
