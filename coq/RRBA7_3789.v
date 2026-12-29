(* RRBA7_3789.v — 5 machine-checked BB(7) RRBA proofs (shard 3789) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3789_00 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RE_1RE0LD_0RF1RA_0LC1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3789_01 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0RE_1RE0LD_0RF1RA_0LC1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3789_02 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_1RE1RG_0RD1LF_1LG1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3789_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD1RC_1LE1RA_1LB0LE_1RD0RG_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3789_04 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_1RG1RE_0RF0RD_1RA0LA_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
