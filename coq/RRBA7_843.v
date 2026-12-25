(* RRBA7_843.v — 5 machine-checked BB(7) RRBA proofs (shard 843) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_843_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RD1LA_1LE0LF_1LF1RE_0RG1LD_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_843_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD1LC_1RE0RF_1LF1LE_0RA0LF_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_843_02 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RE_0LC1LC_1LF1RG_0LA0LD_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_843_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RE_0LA0RF_1RF1RG_0RD0LB_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_843_04 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD1LC_1LA1RE_1LB0RD_1RA1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
