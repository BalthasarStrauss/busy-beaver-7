(* RRBA7_3841.v — 5 machine-checked BB(7) RRBA proofs (shard 3841) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3841_00 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0RB_1LE1LB_0LF1LE_1LG0LD_0RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3841_01 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1LB_1RA1LE_1RF0LE_0RG0RD_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3841_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF1LF_0RC0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3841_03 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0LD_0RA0LA_0RF1RA_0LC0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3841_04 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RD_0RE1RE_1LA0LF_1RD1LE_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
