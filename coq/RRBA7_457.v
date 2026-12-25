(* RRBA7_457.v — 5 machine-checked BB(7) RRBA proofs (shard 457) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_457_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LC_1LA1LG_1RF1RB_1LC0LB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_457_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0LE1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_457_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB1LD_1RA1RE_0LG0LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_457_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LC0LG_1RA0LD_0RC0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_457_04 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD0LF_1LF1LE_1LC1LF_1RB0RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
