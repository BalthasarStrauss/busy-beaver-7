(* RRBA7_798.v — 5 machine-checked BB(7) RRBA proofs (shard 798) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_798_00 : ~halts (TM_from_str "1RB0RE_0LC1LB_0LD1LD_0LE1LA_1LF1RA_0LG---_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_798_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LC_1RG0LB_0LF---_1RC1LC_1RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_798_02 : ~halts (TM_from_str "1RB0RF_0LC1RA_---1LD_1RE0LE_1RF1LE_1LG1RB_0LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_798_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RE_0RB0LE_0LA1LF_0LC0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_798_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1LA_0RF0RB_0LC1LF_1LE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
