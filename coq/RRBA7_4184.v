(* RRBA7_4184.v — 5 machine-checked BB(7) RRBA proofs (shard 4184) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4184_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD0RE_1RA1LC_1RD1LF_0LA0LG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4184_01 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1LE_1LE1RF_0LB0LC_0RA0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4184_02 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_1LC1RE_1RF1RA_1LG1LA_0RC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4184_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RE_0LA0RB_0LF0RG_0LB1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4184_04 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1LA_1LE1LF_0RB1RD_0LG0LC_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
