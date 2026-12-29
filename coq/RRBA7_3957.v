(* RRBA7_3957.v — 5 machine-checked BB(7) RRBA proofs (shard 3957) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3957_00 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD---_1RE1RA_1RF0RD_1LG0LA_0RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3957_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RC1LD_1LA0LE_0RA1LF_0LA1LF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3957_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_0LD0RG_1RE---_1LE1LF_1RA0LG_0LB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3957_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RE0LD_1LB0LC_0RF1LF_1RG---_1RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3957_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0RD_---1LE_0LB0LB_1RA1LG_0RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
