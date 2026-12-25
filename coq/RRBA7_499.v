(* RRBA7_499.v — 5 machine-checked BB(7) RRBA proofs (shard 499) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_499_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1LC_1RA1RE_1LF0RA_1RD0LF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_499_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RF_1RA0RB_0LF0RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_499_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA1LG_1LC1RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_499_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1RD_0LG1RC_0LC0LF_1RG0LD_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_499_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LE0RB_0RB1LC_0LA0RF_1RD0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
