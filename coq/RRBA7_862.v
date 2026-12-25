(* RRBA7_862.v — 5 machine-checked BB(7) RRBA proofs (shard 862) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_862_00 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0RC_1LE0RE_1LF0LD_0LA0LE_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_862_01 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RD_---1LE_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_862_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RC_1LB1LE_1LB1LE_---1RG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_862_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RE_1LE1RA_1LG0LF_1RE0LE_1RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_862_04 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RF1LD_0LE1LC_1RF0LD_0RB0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
