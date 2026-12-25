(* RRBA7_538.v — 5 machine-checked BB(7) RRBA proofs (shard 538) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_538_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RA0LD_1RE1LD_1RF0RA_---1RE_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_538_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_1LB---_1LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_538_02 : ~halts (TM_from_str "1RB1LD_1RC1RD_0RD0RF_1RE0RB_1LE0LF_0RG0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_538_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_0LD1LF_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_538_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_0LC0LF_1RA1LD_1LB---_1LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
