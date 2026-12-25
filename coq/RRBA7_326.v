(* RRBA7_326.v — 5 machine-checked BB(7) RRBA proofs (shard 326) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_326_00 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0RG1LE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_326_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE1LD_0RA1RF_1RA0RB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_326_02 : ~halts (TM_from_str "1RB1RC_1LC1RB_1LE1LD_1LA0LC_1RF1LB_1RG0RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_326_03 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1RE0RA_1LC0LE_1LA0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_326_04 : ~halts (TM_from_str "1RB1LF_0LC1RC_1RE1LD_1RB0RB_1LA1RE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
