(* RRBA7_4044.v — 5 machine-checked BB(7) RRBA proofs (shard 4044) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4044_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RE1LD_1LC0RB_1RG1RA_1LD0RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4044_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RA_0LE1RG_0RA1LF_0LD0LF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4044_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_1RE1LF_0RA0RD_1RC1RG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4044_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LC_0RE1LC_0RB1RF_0RE1RA_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4044_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0RG_1LE0RC_1RA0LC_0RA---_0LG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
