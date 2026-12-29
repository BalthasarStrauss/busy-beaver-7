(* RRBA7_3696.v — 5 machine-checked BB(7) RRBA proofs (shard 3696) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3696_00 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD1RC_1RE0RB_0LA1RG_0LB0LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3696_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA1LD_1LE0RA_1LC0LB_1RD0RE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3696_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LB_1RB0LE_---1LF_1RA0LG_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3696_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LC_1LA0LB_1RE0RF_0RB1RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3696_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB0RE_1RC1RF_0RG0LC_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
