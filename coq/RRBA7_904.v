(* RRBA7_904.v — 5 machine-checked BB(7) RRBA proofs (shard 904) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_904_00 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE---_1LA1LF_1RG0LD_1LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_904_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_0LB1LF_1RB1RD_0LG1RE_1LD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_904_02 : ~halts (TM_from_str "1RB1LC_0RC1LB_1RD0RE_1LA0LD_1RB1RF_1RG1RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_904_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LC_0LE0LF_1LF0RA_1RB1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_904_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA1RE_---0LA_1RD0RF_1RG0RC_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
