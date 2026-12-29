(* RRBA7_3661.v — 5 machine-checked BB(7) RRBA proofs (shard 3661) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3661_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RE_1LA---_1LA0LG_0RB1RD_1RG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3661_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_1LE---_0LB0LG_1RF1LB_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3661_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD0LC_0LE1LF_1RA0RE_---1LB_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3661_03 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RF_1LE---_1RG0LF_0LB0LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3661_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD0LE_1LF0RE_0LD0RC_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
