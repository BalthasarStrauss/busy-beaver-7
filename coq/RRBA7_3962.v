(* RRBA7_3962.v — 5 machine-checked BB(7) RRBA proofs (shard 3962) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3962_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RE_1RF0LC_0RD0RB_1LG0RA_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3962_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RE_0LA0RF_0LB0LA_1RC1LA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3962_02 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RF1LD_1LE0RA_1LB---_0LC0RG_0RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3962_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RB0LD_0RD1LE_1LA0LG_1LD0RB_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3962_04 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA0LC_---1RE_0RF1LB_1RB0RG_0LC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
