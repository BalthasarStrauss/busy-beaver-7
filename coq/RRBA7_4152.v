(* RRBA7_4152.v — 5 machine-checked BB(7) RRBA proofs (shard 4152) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4152_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LE_0LA1RB_1RF0RA_1LG---_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4152_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LF_0LA0RE_1LD1LA_0RG0RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4152_02 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF0LD_1LE---_1LB0LB_1LA0RG_1RF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4152_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RE_1RC1LD_1RF1LC_1RA0RG_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4152_04 : ~halts (TM_from_str "1RB0LD_0RC0LF_0RD0RB_1RE0RA_0LB0RD_1LG---_1LD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
