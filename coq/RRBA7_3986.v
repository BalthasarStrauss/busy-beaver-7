(* RRBA7_3986.v — 5 machine-checked BB(7) RRBA proofs (shard 3986) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3986_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RG_0RD0LA_1RD0RB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3986_01 : ~halts (TM_from_str "1RB0LB_1RC1RB_1RD0RA_0RE---_0LE1LF_1LG0LG_1RA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3986_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LG_1RE0LD_0RF1LB_1RG---_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3986_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1RG_0RF0RF_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3986_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LG_0RE0LF_0RA0LF_1RA1LE_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
