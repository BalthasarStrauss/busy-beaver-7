(* RRBA7_890.v — 5 machine-checked BB(7) RRBA proofs (shard 890) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_890_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC0RF_1LF0LA_1LG---_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_890_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RG1LA_1RF1RE_1RB---_0RC0LA_0RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_890_02 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1LE_0RE1LD_1RF0RG_1LC0LF_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_890_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RB_0LE1LA_1RA1LF_0RG0LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_890_04 : ~halts (TM_from_str "1RB0RF_1RC1LA_0RD---_1LE1RG_0LA0LE_1RD0RB_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
