(* RRBA7_907.v — 5 machine-checked BB(7) RRBA proofs (shard 907) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_907_00 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1RA_0RE0RF_1LF0RC_0LF1RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_907_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_1LE0LF_0LB0LA_1LE---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_907_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LE0LB_1LB0RF_0RD1RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_907_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD1LC_1LE0LB_0LF---_0RF1RG_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_907_04 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD0RG_1RE1RA_0LF---_0LA1LF_0LD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
