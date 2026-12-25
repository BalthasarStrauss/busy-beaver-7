(* RRBA7_736.v — 5 machine-checked BB(7) RRBA proofs (shard 736) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_736_00 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_736_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LA1RD_1RC1LG_0LC0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_736_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RD_1LG0LB_1LA1LB_0LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_736_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LE_1LE0LB_0LF1LA_1RB0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_736_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0RA_1LE0LG_0LA0LD_1RG---_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
