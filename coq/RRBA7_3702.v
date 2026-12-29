(* RRBA7_3702.v — 5 machine-checked BB(7) RRBA proofs (shard 3702) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3702_00 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1LD_1RE0LF_0LC0RA_1LG1RF_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3702_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA0LE_1RF---_0RD1LG_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3702_02 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RE_1LA0RG_1RA0RF_0LD---_1LF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3702_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LA0RE_0RB0RA_0LG---_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3702_04 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE0LD_1LC1RG_1RF1LB_---1RD_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
