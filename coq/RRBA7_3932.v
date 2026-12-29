(* RRBA7_3932.v — 5 machine-checked BB(7) RRBA proofs (shard 3932) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3932_00 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RC_0LA1LB_1RG0LF_0LA0LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3932_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA0LD_0LE1LA_1LC0RE_0LC---_1LB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3932_02 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LF_1LE0RG_---1LA_1RB1LC_1LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3932_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0RG_1LE1LF_1RD0LD_---1LA_0RE0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3932_04 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1LC_1LA1LD_1RF1RB_0LA1LB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
