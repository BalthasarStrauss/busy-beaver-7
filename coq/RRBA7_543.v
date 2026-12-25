(* RRBA7_543.v — 5 machine-checked BB(7) RRBA proofs (shard 543) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_543_00 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD1LE_1LC0LD_1LF0LG_1LA0RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_543_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RD_0RB0LE_1LC0LC_1RA1RG_1LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_543_02 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LD1LC_1RA0LF_1LC0RF_1RG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_543_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1RG_---1LE_0LD1LF_0LA0LC_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_543_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LA1RA_---1LE_1RB0LG_0RB1LE_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
