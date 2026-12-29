(* RRBA7_3698.v — 5 machine-checked BB(7) RRBA proofs (shard 3698) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3698_00 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1LA_---0LE_1LA1LF_1RG0LE_0RC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3698_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0LD_1LE1LA_0RF1LG_---1LA_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3698_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1LD_1LE1RA_1LC0LE_1RD0RG_1LE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3698_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RG---_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3698_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_1LB1RC_1RC1RG_1RA0LD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
