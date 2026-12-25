(* RRBA7_411.v — 5 machine-checked BB(7) RRBA proofs (shard 411) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_411_00 : ~halts (TM_from_str "1RB0LG_1LC---_1LE1RD_1RG0RC_0LF0LE_1RA0RG_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_411_01 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RF_1LE1RC_1LF0LE_1RG0LA_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_411_02 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RC_0LE0LD_1RE0RB_1LG1RE_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_411_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_0LF0RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_411_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE1LD_1LB1RG_1LA1RE_1LA0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
