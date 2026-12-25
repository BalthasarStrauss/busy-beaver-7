(* RRBA7_328.v — 5 machine-checked BB(7) RRBA proofs (shard 328) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_328_00 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RF1LD_1RE0LB_---1LA_1LG0RC_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_328_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LF1LE_1LG1LA_1RB0RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_328_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD0RG_1LE1RB_1RD0LA_0RB0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_328_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LA0LD_1LE0RB_1LF---_0LC0LA_0RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_328_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LF_---0RD_0RG1RA_0RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
