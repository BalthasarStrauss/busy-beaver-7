(* RRBA7_1969.v — 5 machine-checked BB(7) RRBA proofs (shard 1969) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1969_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA---_1RE0RB_0RF0LG_1LG1RE_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1969_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RD_1LE0LE_0RB1LA_1RD0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1969_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RD_1LE0LE_0RB1LA_1RD1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1969_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RG0RD_1RB1RE_1LF0RB_1RD1LE_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1969_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LA_0LA0LF_1RD1RC_1RB0LC_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
