(* RRBA7_4164.v — 5 machine-checked BB(7) RRBA proofs (shard 4164) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4164_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0RB_1LA0LC_0LF1RF_1RB0LF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4164_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LG_0RD0RF_0LE1LE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4164_02 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RB_1LA1LD_1RF0LD_1RD0RG_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4164_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RE_0LA0RF_0LB0LA_1RC1LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4164_04 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1LD_0LC1LC_1RF1LB_1RD0RG_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
