(* RRBA7_3933.v — 5 machine-checked BB(7) RRBA proofs (shard 3933) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3933_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC0LG_1RA0RE_0RG---_1LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3933_01 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RA_1LE0LD_1LB0LF_1LC0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3933_02 : ~halts (TM_from_str "1RB1RD_0RC0RF_1RD1RA_1LE---_0LG1LB_0RE0LD_1RF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3933_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_1RF1LC_1LA0RF_0RC0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3933_04 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LB0LD_1LE0LB_0LF0LC_1LG0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
