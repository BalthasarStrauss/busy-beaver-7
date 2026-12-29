(* RRBA7_3884.v — 5 machine-checked BB(7) RRBA proofs (shard 3884) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3884_00 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RD_0RE1RE_1LF0LA_1LG0LD_1LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3884_01 : ~halts (TM_from_str "1RB0RC_1LC0RD_---0LD_1RA1RE_0LF1LG_1RF0LE_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3884_02 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LD1RF_0RB0LB_0LF1RD_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3884_03 : ~halts (TM_from_str "1RB0RD_0LC---_1RA0RD_1RE0LF_1LF0RG_0LG0LE_0RC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3884_04 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD0LC_0RE1RA_0LB1RF_0RG---_1LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
