(* RRBA7_460.v — 5 machine-checked BB(7) RRBA proofs (shard 460) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_460_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_460_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_1RF0RB_0LC0RE_0RG0RD_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_460_02 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LD1RE_1RC1LD_1RF0RC_1LA0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_460_03 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE0LE_1LA0RB_0RE0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_460_04 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0LG_1LE0RA_1LF0LE_0LA1LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
