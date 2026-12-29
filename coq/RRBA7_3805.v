(* RRBA7_3805.v — 5 machine-checked BB(7) RRBA proofs (shard 3805) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3805_00 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LB_1RA1RC_0RD1RB_---1RG_1LG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3805_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RG0RD_0LE---_1LA0RC_1RC1LG_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3805_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_0LE1LD_1RA0LB_1RG0RB_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3805_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE0LA_0RF0LB_1LF1LB_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3805_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LE_0RF0LD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
