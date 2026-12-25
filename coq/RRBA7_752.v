(* RRBA7_752.v — 5 machine-checked BB(7) RRBA proofs (shard 752) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_752_00 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LE0LC_1RA1LF_1LC0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_752_01 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD---_1LE1RG_1LF0LF_0LB0RG_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_752_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RF_1RC0RA_0RG1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_752_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_0RG0RD_1LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_752_04 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LA_1LE1RE_1LB0LF_0RG0RB_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
