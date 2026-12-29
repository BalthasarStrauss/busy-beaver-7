(* RRBA7_4111.v — 5 machine-checked BB(7) RRBA proofs (shard 4111) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4111_00 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RF_1RE0RB_0LF1RG_0LB0LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4111_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RE_1RF1LE_1LD1LA_1RC0RF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4111_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_1LD---_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4111_03 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD0RC_0RB1LE_0RC1LC_0LA0LF_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4111_04 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RG0LD_1LE1LD_1LA0LF_0RC0RE_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
