(* RRBA7_3955.v — 5 machine-checked BB(7) RRBA proofs (shard 3955) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3955_00 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RG1RD_1LA1RA_0LF1RF_0RC0LC_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3955_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC1LD_1RB---_1LF1LG_1RA0LA_0LF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3955_02 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0LA_0LA0RF_1LC1LE_1RG0RD_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3955_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0RB_1LA0RG_1LF---_1LC0LG_0LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3955_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1LG1RC_1RA0LD_1RC1RE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
