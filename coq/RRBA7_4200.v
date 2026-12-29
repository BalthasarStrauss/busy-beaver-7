(* RRBA7_4200.v — 5 machine-checked BB(7) RRBA proofs (shard 4200) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4200_00 : ~halts (TM_from_str "1RB---_1LC0RB_0RE0LD_0LC0LF_1LC1RA_1LG0RD_0LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4200_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_0RE0LF_1RF0RG_0RA0RG_0LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4200_02 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_0RE0LF_1RF0RG_1RG0RA_0LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4200_03 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE1RA_0LB1RF_1RG0RB_1LF1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4200_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_0RE0LG_1LE1RF_1RB0RE_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
