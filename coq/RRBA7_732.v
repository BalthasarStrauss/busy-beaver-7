(* RRBA7_732.v — 5 machine-checked BB(7) RRBA proofs (shard 732) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_732_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RF_1RB0RB_1RF1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_732_01 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RE_1LA1RB_1RC1LB_0LA0LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_732_02 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0LD_1LE1LF_0LC0RF_1LD0RC_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_732_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RD1RB_1LE1RG_0LF0LE_1RC1LF_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_732_04 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RD_1LE0LF_0RG1LD_1RG1LG_1LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
