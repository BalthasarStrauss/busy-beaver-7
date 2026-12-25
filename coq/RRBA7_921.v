(* RRBA7_921.v — 5 machine-checked BB(7) RRBA proofs (shard 921) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_921_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RE1LD_1RA1RF_0RE0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_921_01 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RE_1RB1LD_1RB0LF_1LG0RA_0LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_921_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF1RE_1LC0RB_0LE0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_921_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RG_0LE1LF_---1LA_0LC0LF_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_921_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RE0LD_1LC0LG_1LG0RF_0RA---_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
