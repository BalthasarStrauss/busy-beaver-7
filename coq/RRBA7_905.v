(* RRBA7_905.v — 5 machine-checked BB(7) RRBA proofs (shard 905) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_905_00 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0RE_0LA0LD_0RD1RF_0RG---_1RC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_905_01 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LC0RA_1LA0RE_0LC0LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_905_02 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RB_1LE0LD_1RF1LD_1RA0RF_1RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_905_03 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD0RG_1LD0RB_0LF0RB_0LE0LA_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_905_04 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0LA_1LE0RC_0LG1LF_1RG0RB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
