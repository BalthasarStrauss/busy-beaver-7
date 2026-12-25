(* RRBA7_914.v — 5 machine-checked BB(7) RRBA proofs (shard 914) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_914_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE1LD_1LF1RF_0RB0RE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_914_01 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1RE1LD_1LD1RF_1LA0RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_914_02 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1RC_1LF1LE_0LA0LD_1LA0LB_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_914_03 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LB0RA_1LG1LF_0LD0LF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_914_04 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1LB0LD_1RA0RC_0LG0LE_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
