(* RRBA7_936.v — 5 machine-checked BB(7) RRBA proofs (shard 936) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_936_00 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RC1LD_0RB0LF_1RA0LA_1LD0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_936_01 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD---_1LE0LD_0RE0RA_1RG1RE_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_936_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1LG_0LE1LG_1LF---_0LA1LB_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_936_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LF1LD_0RE0LC_1RD1RA_1RB0LG_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_936_04 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0RF_1LB1LC_0RA1LF_0LG0LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
