(* RRBA7_4046.v — 5 machine-checked BB(7) RRBA proofs (shard 4046) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4046_00 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LE_0RE1RC_0LE1LF_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4046_01 : ~halts (TM_from_str "1RB---_0LC0RB_1LD1LB_0RE1LF_1LF1RD_1LG0RG_1LA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4046_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RA_1RE0RA_1LB1LF_0LG0LE_1RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4046_03 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RG_1LA1LD_1LF0RA_1RC0LG_0LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4046_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LE_1RA0LG_0RD0RE_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
