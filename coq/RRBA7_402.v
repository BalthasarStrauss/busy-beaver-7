(* RRBA7_402.v — 5 machine-checked BB(7) RRBA proofs (shard 402) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_402_00 : ~halts (TM_from_str "1RB0LD_0LC---_1RE1LD_0RE0LA_1RF1RE_1LC1RG_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_402_01 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RA0LD_1LE1LF_1RB0RD_0LC1LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_402_02 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0RA_1LF0LE_0RG1RG_0RD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_402_03 : ~halts (TM_from_str "1RB---_0LC0LD_1LD0RC_1RE0LF_0RA1RC_0RE1LG_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_402_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB1LD_1LA---_1RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
