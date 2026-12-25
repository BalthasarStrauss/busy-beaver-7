(* RRBA7_809.v — 5 machine-checked BB(7) RRBA proofs (shard 809) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_809_00 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD0RF_1LA1RE_1RG1LB_0LA---_1RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_809_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_0RE1RB_1LF1RD_0LB0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_809_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LA_1LF1RF_1RA1RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_809_03 : ~halts (TM_from_str "1RB---_1RC1RD_0LD0RD_1RA1LE_0LF1LC_1RG0LE_0RG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_809_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1RC_0RB1LE_1RC0LD_0RC1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
