(* RRBA7_884.v — 5 machine-checked BB(7) RRBA proofs (shard 884) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_884_00 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_1LB1RD_1RD0RE_1LF0LG_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_884_01 : ~halts (TM_from_str "1RB---_0RC0LB_0LD0LA_1RE1LG_1LF0RE_1LB1LD_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_884_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LD0LC_1RE1LA_1RF0RE_1RA1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_884_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LB_1LE0LG_0RA1RE_0RE0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_884_04 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
