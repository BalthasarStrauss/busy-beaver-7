(* RRBA7_870.v — 5 machine-checked BB(7) RRBA proofs (shard 870) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_870_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LG0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_870_01 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LE0LD_1RF0RC_1RG---_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_870_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE1LG_0LA1LC_1LC0LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_870_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1LF1RC_1LG1LE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_870_04 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1LE1RC_1LF0LG_1LA1LD_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
