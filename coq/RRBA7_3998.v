(* RRBA7_3998.v — 5 machine-checked BB(7) RRBA proofs (shard 3998) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3998_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LB_1RE0LC_0LF0RA_1RB1LE_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3998_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_0RA1LC_0RF1RA_0RB1LD_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3998_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1LE0LB_1RF0LG_---0RG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3998_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1LD_1LE1RA_1LC0LE_1RD0RG_1RC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3998_04 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LB1RC_1RA0LG_1RC1RG_1RE1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
