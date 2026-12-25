(* RRBA7_118.v — 5 machine-checked BB(7) RRBA proofs (shard 118) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_118_00 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1RE1RC_1LF---_1LA1LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_118_01 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0LA---_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_118_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD0LE_1LE1RC_0LA1LF_0LE1LB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_118_03 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RB_0LE0LD_1RA1LF_0LD0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_118_04 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LE0RD_---1LB_0RA1LF_0LG---_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
