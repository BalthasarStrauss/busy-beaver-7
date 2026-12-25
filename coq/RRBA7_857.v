(* RRBA7_857.v — 5 machine-checked BB(7) RRBA proofs (shard 857) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_857_00 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RE_1LG0LE_1RA1LF_0RA1RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_857_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LE0RD_0LF1LB_0RA1LD_0LG1LB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_857_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LD1LD_1RE0LC_0RE1LF_1RB1LG_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_857_03 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD0LB_1RE1RG_0RF0RD_1LA1RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_857_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA---_0LE1LD_1RF0LA_0RG0RF_1LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
