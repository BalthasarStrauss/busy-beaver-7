(* RRBA7_961.v — 5 machine-checked BB(7) RRBA proofs (shard 961) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_961_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1RD_0RB1LA_1LD0LD_1RE1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_961_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0RF0RD_1LC1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_961_02 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LC0LC_1LA0RE_1LE0LG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_961_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RE0LD_1RE---_1LA1LF_0LG0LF_0RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_961_04 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LG0RD_1LB1RE_0LA0RE_1RD---_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
