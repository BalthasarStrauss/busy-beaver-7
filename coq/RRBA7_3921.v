(* RRBA7_3921.v — 5 machine-checked BB(7) RRBA proofs (shard 3921) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3921_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB0LC_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3921_01 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD0LC_0LE0LE_1RF0LG_1RB---_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3921_02 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1LE_0RF0LC_0LC0LB_1RB1RA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3921_03 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE0RA_1RF0LG_1LC0LF_0RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3921_04 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1LE0LA_1RF1LB_0RG0RC_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
