(* RRBA7_4062.v — 5 machine-checked BB(7) RRBA proofs (shard 4062) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4062_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1RE1LD_0LD0RA_0RE1RC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4062_01 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD1RG_0LE0RB_0RA0LC_0LA1RB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4062_02 : ~halts (TM_from_str "1RB1LG_0RC1LE_1LD0RF_1LE---_0LA1LC_0RB0LD_1LB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4062_03 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_0LE1RB_---1LA_1LF1LA_0LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4062_04 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RG1LD_1LE0LC_1LF---_1LC1RA_0LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
