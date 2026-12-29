(* RRBA7_4026.v — 5 machine-checked BB(7) RRBA proofs (shard 4026) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4026_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LF1LD_1LA0RC_1LB0RD_1LG1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4026_01 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RD_0RF0LA_1LA0RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4026_02 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LD_0RE0LA_1RF0RB_1LD0RF_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4026_03 : ~halts (TM_from_str "1RB0LC_0LC---_0LA1LD_0RE1LC_1RA0RF_1RG0RE_0LD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4026_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LB_1RC1LF_1LB0LE_0LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
