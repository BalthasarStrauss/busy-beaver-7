(* RRBA7_4039.v — 5 machine-checked BB(7) RRBA proofs (shard 4039) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4039_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1RG_0LD1RE_1RF0RB_1RA---_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4039_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LC_1LE0RB_0LF0LE_0RA0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4039_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1LB0RD_0RF1RF_0RD0LG_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4039_03 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1RF_0LF1LE_0LF1RB_1RG0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4039_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RG_0RF1LE_---1LC_0LA1LA_0RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
