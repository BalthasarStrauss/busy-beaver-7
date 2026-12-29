(* RRBA7_3684.v — 5 machine-checked BB(7) RRBA proofs (shard 3684) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3684_00 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LC0LB_1RA0RE_0RD0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3684_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RF_1RA1LE_0LA0LD_0RE1LD_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3684_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0LC_1LF0LG_1LG0RB_0LD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3684_03 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1RD_1LE1LA_1RF1LE_---1RG_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3684_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RC_1LB0RG_---1LF_1LB1LG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
