(* RRBA7_3830.v — 5 machine-checked BB(7) RRBA proofs (shard 3830) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3830_00 : ~halts (TM_from_str "1RB0RC_0LC0RA_---0LD_1LE1RG_1LF0LD_1RC1LD_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3830_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LG1LD_1RE1LD_1LF0RF_1LA0RF_0LC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3830_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RC_1RE0LD_0LF0RG_1RD1LC_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3830_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0RD_1RF1LE_1LF0LA_1LD0RG_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3830_04 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE1RD_0LB1RF_0RG---_1LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
