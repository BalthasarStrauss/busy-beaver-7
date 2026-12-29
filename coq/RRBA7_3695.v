(* RRBA7_3695.v — 5 machine-checked BB(7) RRBA proofs (shard 3695) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3695_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA---_0RG0RF_0RC0RE_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3695_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RC1LD_1LE0LA_1LB---_1RB1LG_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3695_02 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LA_---1LC_1LC0LF_1LG0RG_1LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3695_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LF_1LG0RE_0RC1RE_1RC0LA_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3695_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LC_0LC0RA_0RD0RF_1LD1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
