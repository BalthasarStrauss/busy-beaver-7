(* RRBA7_4131.v — 5 machine-checked BB(7) RRBA proofs (shard 4131) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4131_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LB0LD_1LE0LF_1RA0LC_0RG1RE_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4131_01 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1LA_1LE1LF_0RB1RD_1LG0LC_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4131_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0RC1RF_0LF1LG_1LA1RF_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4131_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_0RE0LF_0RF1RA_0LC1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4131_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LC_0RE0LF_1LD1RA_0LC1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
