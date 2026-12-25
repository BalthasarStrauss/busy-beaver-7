(* RRBA7_247.v — 5 machine-checked BB(7) RRBA proofs (shard 247) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_247_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LF_1LE0LD_0RF0LC_1RB0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_247_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1RE1RA_0LF1RC_1RB1LF_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_247_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_0RE0LC_1LF1RD_0LB0LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_247_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LG0LD_1LE---_1LF0RE_1RA1LE_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_247_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0RA_1RD1LF_1RA0RG_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
