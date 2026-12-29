(* RRBA7_3949.v — 5 machine-checked BB(7) RRBA proofs (shard 3949) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3949_00 : ~halts (TM_from_str "1RB1RF_0RC0RC_0RD---_0LE1RA_1LD1LF_1RG0LF_1RA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3949_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_0LE---_0RA1LF_1RA0LG_0LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3949_02 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RB_0LE---_0RA1LF_1RA0LG_0LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3949_03 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RB_0LE---_0RA1LF_1RA0LG_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3949_04 : ~halts (TM_from_str "1RB1RF_1RC0RE_0LD0RA_1LF1LE_0LA1LA_0RG0LD_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
