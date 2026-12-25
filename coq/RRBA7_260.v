(* RRBA7_260.v — 5 machine-checked BB(7) RRBA proofs (shard 260) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_260_00 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1RE1LD_1LD1RF_1LA0RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_260_01 : ~halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_1LE0LD_1RF1RE_0LB1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_260_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RC0RD_1LF1RE_1RD0RA_0LC0LF_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_260_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RC_0RE0LA_1RF1LG_1RG---_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_260_04 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD1LC_1LA1RE_1RD0RD_0RE0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
