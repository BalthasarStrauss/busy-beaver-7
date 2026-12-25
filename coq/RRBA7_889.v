(* RRBA7_889.v — 5 machine-checked BB(7) RRBA proofs (shard 889) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_889_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1RF0LE_1LF---_1LB1LG_1RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_889_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_1LA1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_889_02 : ~halts (TM_from_str "1RB1RD_0LB1LC_1LD0LE_0RA1RC_0LC1LF_1LG1RA_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_889_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RF0LD_1LA0LE_0RF1LC_1LG0RE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_889_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RA_0RB1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
