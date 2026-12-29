(* RRBA7_4102.v — 5 machine-checked BB(7) RRBA proofs (shard 4102) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4102_00 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0LC_1LE1RF_0LB0LC_0RA1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4102_01 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0LC_1RE1RF_0LB1LE_0RA0RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4102_02 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LD1RF_0LF0LB_0LF1RD_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4102_03 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1RA_0LF0LE_1LC0LE_1RF0RC_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4102_04 : ~halts (TM_from_str "1RB0RD_0LC0RC_0LG1LD_1RA0LE_1LF---_1LD0LC_0RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
