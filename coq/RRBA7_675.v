(* RRBA7_675.v — 5 machine-checked BB(7) RRBA proofs (shard 675) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_675_00 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LG_0LE1LG_1LF0RA_0LA1LC_1RC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_675_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0RE1LB_1RG0LF_0LE---_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_675_02 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1RE_1LA0LA_0RF0RG_0RC1RC_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_675_03 : ~halts (TM_from_str "1RB0RG_0LC1LG_1LF1LD_0RE0LE_1LB1RA_0RA---_1LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_675_04 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_0LG0LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
