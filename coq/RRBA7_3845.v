(* RRBA7_3845.v — 5 machine-checked BB(7) RRBA proofs (shard 3845) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3845_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RB1LD_0RE0LF_1LF1RA_0LA1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3845_01 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LB_0RE1RE_1LF0LA_1LG0LD_1LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3845_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0RA_0LE---_1RD1LF_0LA1LA_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3845_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RA_1RE0LD_1LB0RA_0RE0LC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3845_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LF_1LF1RE_1RB0RD_0LE0LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
