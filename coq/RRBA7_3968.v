(* RRBA7_3968.v — 5 machine-checked BB(7) RRBA proofs (shard 3968) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3968_00 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RC_0LF0RE_0LG1LA_1RC1LE_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3968_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_1RE0LD_1LF1RB_1RE1LG_1LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3968_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1LD_0LE0LG_1LG1LF_0LD0LB_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3968_03 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LA0LD_0RE0LG_1LC---_1RB0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3968_04 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1RD_0RB---_1RB1LF_0LB0RE_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
