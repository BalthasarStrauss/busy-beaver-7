(* RRBA7_295.v — 5 machine-checked BB(7) RRBA proofs (shard 295) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_295_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_1LG0RE_0LG1RF_0RD0LB_1RD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_295_01 : ~halts (TM_from_str "1RB0LC_1LA0LC_0LB1LD_1RE0LG_---0RF_1RF0RA_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_295_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0LG_0LE1RA_1LF---_1LC0LF_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_295_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1RC_0LA1RE_0RC0LD_0LE0LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_295_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LA1LE_1LF0LD_1RE0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
