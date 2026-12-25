(* RRBA7_194.v — 5 machine-checked BB(7) RRBA proofs (shard 194) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_194_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RE1LD_0RE1LA_1RB0LF_1LA---_0LC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_194_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LF_1LA0RA_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_194_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_1RG0RD_1LA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_194_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RC_1LE0RA_1LB0LF_1RF1LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_194_04 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_0RB0LF_0LA1LG_1LE---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
