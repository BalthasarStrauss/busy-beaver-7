(* RRBA7_3885.v — 5 machine-checked BB(7) RRBA proofs (shard 3885) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3885_00 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LF_1LE1RA_0RC0LC_1LG1RE_1RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3885_01 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD1LG_1RA0LE_1LA0LC_---1RG_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3885_02 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA0LG_1RF1RA_0LE1LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3885_03 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RA1LD_1LE0LF_1RC0RF_1LG0LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3885_04 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD---_1LE0LF_0RG0LB_1LD1LD_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
