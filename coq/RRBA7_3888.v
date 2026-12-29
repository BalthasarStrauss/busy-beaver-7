(* RRBA7_3888.v — 5 machine-checked BB(7) RRBA proofs (shard 3888) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3888_00 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0LA_1RE1RF_1RF1RG_0LE0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3888_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD1LF_0LE0LC_1LA0LB_0RB0LG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3888_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LF_0LG0RE_0RC1RE_1RC0RD_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3888_03 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RF_1RF1LE_0LA0LD_0RE1RG_1LG0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3888_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD0RA_1RF1LE_0LF0LD_1RB1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
