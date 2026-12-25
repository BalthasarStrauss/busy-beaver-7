(* RRBA7_646.v — 5 machine-checked BB(7) RRBA proofs (shard 646) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_646_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RG1LD_1RE1LG_1LF0RE_1LA---_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_646_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_646_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1RE1LE_0LA0LD_1LA0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_646_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_0RE0LC_1LF1RD_0LB0LG_1RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_646_04 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD1RC_1LE1RC_0LB0LG_0LA0LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
