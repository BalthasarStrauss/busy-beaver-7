(* RRBA7_3892.v — 5 machine-checked BB(7) RRBA proofs (shard 3892) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3892_00 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LB0RA_0LF0LD_1LA1LG_1LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3892_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1RA_0LB1RF_0RG1RG_1LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3892_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1RE0LD_1LB0RA_0RE0LC_1RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3892_03 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_1LF0LB_1RF1RD_1RG0LE_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3892_04 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD0RE_1LA0RF_0RC1RD_1RG1LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
