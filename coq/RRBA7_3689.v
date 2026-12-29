(* RRBA7_3689.v — 5 machine-checked BB(7) RRBA proofs (shard 3689) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3689_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_1RB0LE_1LF1LG_1RD0LD_0LF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3689_01 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1LE_1LC0LF_0LG0RD_1LE1RG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3689_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RF1LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3689_03 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_0RE0LC_1LF0RG_1RE---_1LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3689_04 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RG1RD_0LE1LE_0LF1LD_1RA1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
