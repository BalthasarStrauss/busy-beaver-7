(* RRBA7_481.v — 5 machine-checked BB(7) RRBA proofs (shard 481) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_481_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LC_0LE---_1RA1LE_1RE0RA_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_481_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_0LE1RG_0RB0RF_1LD---_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_481_02 : ~halts (TM_from_str "1RB0RG_1LC1LB_---1RD_1LE0RD_0LE0LF_1RG1LF_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_481_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LG_1LA1LE_1LC0LB_1RE0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_481_04 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LF1RD_1LE---_0RC0LE_1RA0RG_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
