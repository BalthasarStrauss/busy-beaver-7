(* RRBA7_085.v — 5 machine-checked BB(7) RRBA proofs (shard 85) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_085_00 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RG1RD_0RE---_0LF1RC_1LA0LA_0RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_085_01 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_085_02 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE0RG_1LA0RD_1LD0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_085_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_0RD1LD_1LC1LA_1RD1RE_0LG0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_085_04 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LE1RD_0RC0RE_0LA0RG_0LB1LA_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
