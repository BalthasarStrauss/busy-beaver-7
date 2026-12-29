(* RRBA7_4003.v — 5 machine-checked BB(7) RRBA proofs (shard 4003) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4003_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RF1LD_1LA0LA_0RB0RF_1RG---_1LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4003_01 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1RD_0RB---_1RB1LF_0LB0LF_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4003_02 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RE_1LA0RF_0RC1RD_0RG1LA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4003_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LE---_0LA0RB_0LG0LF_0RB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4003_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0LC_0RF---_0LG0RB_1RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
