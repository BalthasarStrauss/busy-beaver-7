(* RRBA7_3425.v — 5 machine-checked BB(7) RRBA proofs (shard 3425) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3425_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0LF1LE_1LC0LA_0RB1LG_0LB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3425_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RB_0RF---_0LG1RC_1RF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3425_02 : ~halts (TM_from_str "1RB0LB_0LC1LG_0LA0RD_0RE1RC_1RF1LB_1LE1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3425_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD0LC_1LA1RF_1LC1LC_0RD0RG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3425_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1LF0LA_1RF0RG_0RE1LA_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
