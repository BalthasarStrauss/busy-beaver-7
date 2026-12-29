(* RRBA7_3761.v — 5 machine-checked BB(7) RRBA proofs (shard 3761) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3761_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_0RD0LE_1RE0LA_1LF0RA_0LC1LB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3761_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LA1RD_1RB0RE_1LF---_0LG0RF_1LC1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3761_02 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RG_1RE0RA_1LB1RF_1RA0RE_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3761_03 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1LA_1LE0LF_0RC0LF_1LB1RD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3761_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_0LA0LD_1LF---_0RB1LC_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
