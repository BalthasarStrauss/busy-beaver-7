(* RRBA7_301.v — 5 machine-checked BB(7) RRBA proofs (shard 301) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_301_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0LC_1LE1RE_1LA1RE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_301_01 : ~halts (TM_from_str "1RB1LE_1LC1LA_---1LD_1RB1LB_1RF0LG_0RF0RA_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_301_02 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0LC_1LE0RA_1RA1RC_1RG0RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_301_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1RF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_301_04 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD0RE_1RA0RA_1RF1LC_1LE1RD_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
