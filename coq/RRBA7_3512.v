(* RRBA7_3512.v — 5 machine-checked BB(7) RRBA proofs (shard 3512) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3512_00 : ~halts (TM_from_str "1RB0LB_0LC1LB_0RE1LD_1RA0RA_1RF---_1LA0RG_0RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3512_01 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RC_1RE0RC_1LF0LC_0LG1LA_0LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3512_02 : ~halts (TM_from_str "1RB0RF_0RC1LA_1RD---_1LE0LB_1RG0LF_1LE0LD_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3512_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RA_1LC0LE_1LG0RD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3512_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_0RE1RC_1RF0LC_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
