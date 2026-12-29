(* RRBA7_3803.v — 5 machine-checked BB(7) RRBA proofs (shard 3803) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3803_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RA_0LE---_1LF1LF_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3803_01 : ~halts (TM_from_str "1RB---_1LC1LB_0RG0LD_0LE1RC_1RF0LB_1RE0RA_0LF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3803_02 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0RF_1RF1LE_1LA0LD_0RE1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3803_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LA1LF_1LB0LD_0LC1LG_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3803_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LC_1RA0LE_0RD1LE_0RG0LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
