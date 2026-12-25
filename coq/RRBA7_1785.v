(* RRBA7_1785.v — 5 machine-checked BB(7) RRBA proofs (shard 1785) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1785_00 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE0RD_1RC0LG_0LF0RE_1LD1LB_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1785_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RA1LD_1LA0RD_0RC1LF_0LA1LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1785_02 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RG_1LF0RE_---0LD_0LA0RB_1RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1785_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_0LG---_1LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1785_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_1RC0RE_1LF1RD_1LC0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
