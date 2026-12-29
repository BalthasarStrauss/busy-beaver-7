(* RRBA7_3978.v — 5 machine-checked BB(7) RRBA proofs (shard 3978) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3978_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LE_1LF1LB_0LD0RE_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3978_01 : ~halts (TM_from_str "1RB0RG_1RC1LB_0LB0RD_1RE1LC_1RA0RF_0RC0LB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3978_02 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RA_1LE1LE_0LA0LF_1RA1LE_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3978_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF---_0RB1RG_1LG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3978_04 : ~halts (TM_from_str "1RB1LB_1LC0RB_0RD1LD_1LA1LE_0LF0LE_0RA1LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
