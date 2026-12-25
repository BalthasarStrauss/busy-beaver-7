(* RRBA7_350.v — 5 machine-checked BB(7) RRBA proofs (shard 350) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_350_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_0LE---_0RC0LB_1LA1LG_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_350_01 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RA0RE_1LF1RG_0LD1LB_0RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_350_02 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LD1LC_0LE0RF_1LA0LF_0RA1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_350_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0LG0RD_1LC---_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_350_04 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LD1LB_1RE1LA_0LF0RF_0RG1LF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
