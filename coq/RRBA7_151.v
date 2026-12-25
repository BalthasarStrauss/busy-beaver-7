(* RRBA7_151.v — 5 machine-checked BB(7) RRBA proofs (shard 151) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_151_00 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_1LE0LC_0LF1LA_1RD---_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_151_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE0RF_1RA0RB_1LE1RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_151_02 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RF1LD_1RE1LG_1LB0RE_1LA1RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_151_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RE0LD_1RA1LF_1RC1LC_0RG0LA_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_151_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_0LB0LD_0RF0LC_1RG1RF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
