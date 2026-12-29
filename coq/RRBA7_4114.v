(* RRBA7_4114.v — 5 machine-checked BB(7) RRBA proofs (shard 4114) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4114_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_1RF1RA_1LB0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4114_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RE0LD_0LB1LF_0LB1RA_0LC0LE_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4114_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LC_0RE1LC_0RB1RF_0RE1RA_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4114_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD0RF_1LE0LD_1RC1LF_1RA1RD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4114_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE0RD_---0LB_1RF1RC_1LG0RE_0RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
