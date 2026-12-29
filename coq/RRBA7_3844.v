(* RRBA7_3844.v — 5 machine-checked BB(7) RRBA proofs (shard 3844) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3844_00 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1RD_1LA---_1LA0LG_0LG0RC_1RC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3844_01 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LA_0RE1RA_0LB1RF_0RG---_0RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3844_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LB---_1LA1LF_1LG0LA_1RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3844_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0RF_0LF1RE_1LD1LA_0RB1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3844_04 : ~halts (TM_from_str "1RB0RD_0LC0RD_0LG1LD_1RA0LE_0LF---_1LB0RF_0RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
