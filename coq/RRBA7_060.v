(* RRBA7_060.v — 5 machine-checked BB(7) RRBA proofs (shard 60) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_060_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RB_0LE1LC_1RA1LF_1LD1LB_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_060_01 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LC1LD_0LE0LG_0LF1RF_1RG---_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_060_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RC_0RB1LE_1LC0LF_0LG0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_060_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF0LE_0RA0RF_1LC0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_060_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LC---_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
