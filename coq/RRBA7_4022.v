(* RRBA7_4022.v — 5 machine-checked BB(7) RRBA proofs (shard 4022) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4022_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA1LD_1LE0RA_1LC0LB_1RD0RE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4022_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RE_1LE1LD_1RA0LF_0LD1LB_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4022_02 : ~halts (TM_from_str "1RB1RF_1RC1RB_0LD0RA_1RC1LE_1LF1LA_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4022_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE0LD_1RE1LC_1LD0RF_0RG---_0RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4022_04 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LC_0RE1LB_1RG1RF_0RB0LD_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
