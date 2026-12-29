(* RRBA7_3781.v — 5 machine-checked BB(7) RRBA proofs (shard 3781) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3781_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LD1LA_1RE1RA_1RA1RF_0RB0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3781_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_0LF1LE_1RF0RE_1LA0RF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3781_02 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD---_1RE1LF_0RF0LA_1LA0LD_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3781_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD0RB_1LG1LC_1RF0LA_1RD0RC_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3781_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LE_0LA1RB_0RF0RA_1LC---_1LD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
