(* RRBA7_486.v — 5 machine-checked BB(7) RRBA proofs (shard 486) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_486_00 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RF1LD_1RE0LB_---0RC_1LG0RC_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_486_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LF1LD_0RB0LC_1RE1RA_1RG1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_486_02 : ~halts (TM_from_str "1RB1RB_1LC1LD_1LE1LA_---0LB_1RF0LF_0RG0RF_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_486_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1RD_1LA0LF_1LG0LA_1RG1RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_486_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE0LD_0RC0LG_1LF---_1RA0LB_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
