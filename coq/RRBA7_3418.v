(* RRBA7_3418.v — 5 machine-checked BB(7) RRBA proofs (shard 3418) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3418_00 : ~halts (TM_from_str "1RB0RA_0LC1RC_0RE0LD_1LB1LG_1RF---_1RA0RG_0LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3418_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA0RG_0RC1RE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3418_02 : ~halts (TM_from_str "1RB0RA_1RC0LA_0RD0LD_1LE0LG_1LF---_1RA0LC_1RF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3418_03 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE0LD_1RD1RE_0LF0LG_0LA1RF_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3418_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LA0LD_1LE1LG_1LC0LE_1LG1RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
