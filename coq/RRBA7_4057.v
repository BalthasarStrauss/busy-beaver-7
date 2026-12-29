(* RRBA7_4057.v — 5 machine-checked BB(7) RRBA proofs (shard 4057) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4057_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RF_0RE0LD_1LF1RA_1LG---_1RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4057_01 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LB0LD_1LE1LG_1RA0LC_1RA---_0RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4057_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LB_0RA1RB_1RA---_0RG1RB_0LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4057_03 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD0RE_1RC1LD_1RF1LC_1RA0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4057_04 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LD0LB_1LE0LD_1RA0LF_1LB0LF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
