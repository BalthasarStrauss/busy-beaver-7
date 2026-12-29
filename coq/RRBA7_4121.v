(* RRBA7_4121.v — 5 machine-checked BB(7) RRBA proofs (shard 4121) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4121_00 : ~halts (TM_from_str "1RB0LC_1LC1LA_1RD0LB_1RF1RE_0RD1RG_0LB0RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4121_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LE_1LC1RC_0RC1RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4121_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LF_0LE---_1RF1LA_1LE0RD_0LG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4121_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_0LD0RE_1RC1LD_1RF1LC_1RA0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4121_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RC_1LA0LF_0RB1RF_1LA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
