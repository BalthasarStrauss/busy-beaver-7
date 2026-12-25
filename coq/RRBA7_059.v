(* RRBA7_059.v — 5 machine-checked BB(7) RRBA proofs (shard 59) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_059_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_0RB1RE_1RG---_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_059_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_1LE1RG_0LA0LA_1RC---_1LD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_059_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE0RA_1LA1LE_1RD0RG_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_059_03 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1LF_---0RE_1LC1RE_1LG0LC_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_059_04 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_0LE0LF_1RC1LA_0RB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
