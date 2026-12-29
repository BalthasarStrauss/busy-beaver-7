(* RRBA7_4118.v — 5 machine-checked BB(7) RRBA proofs (shard 4118) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4118_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RF1LD_1LA0LG_0RB0RF_1RD---_1LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4118_01 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RE_1LA0RB_0RD0RF_1RG---_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4118_02 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RE_1LA---_0RC0RE_1RD1RG_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4118_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RE_0LE1RD_1LF0RG_1LB0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4118_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF---_1LC0RB_1RD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
