(* RRBA7_2228.v — 5 machine-checked BB(7) RRBA proofs (shard 2228) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2228_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0RA_1LA0LB_---1RF_0RG0RF_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2228_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB0LD_1LE0LG_0LB1LF_0LD1RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2228_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LD_0RF0RG_1RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2228_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LG_0LE1RE_0LA0RF_1RC0RC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2228_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RC_0LE0LD_1RF0RC_1RF0RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
