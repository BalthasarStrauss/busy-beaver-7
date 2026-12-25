(* RRBA7_037.v — 5 machine-checked BB(7) RRBA proofs (shard 37) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_037_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1RE_0LA0RB_0RD0RG_1LA---_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_037_01 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD1RG_---0RE_0RF1RE_1LF1LB_0RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_037_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LG_0RC---_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_037_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RB1RD_1LG0RE_1RF---_1LG0RD_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_037_04 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE1RD_---0LA_1LF0RF_1RG0RE_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
