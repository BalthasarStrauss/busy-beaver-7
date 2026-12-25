(* RRBA7_939.v — 5 machine-checked BB(7) RRBA proofs (shard 939) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_939_00 : ~halts (TM_from_str "1RB---_1LC1RA_1RD1LC_1RB1RE_1RA1RF_1LG0RD_1RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_939_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0LC_0LB1RE_1LA1RE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_939_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LA1LD_1LA0LF_1RG1RF_1RA1RC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_939_03 : ~halts (TM_from_str "1RB0LG_1LC1RG_0LA0RD_0RC0LE_1RF---_0RB0LC_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_939_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1RD_1LE0LC_1RB0LF_1LD1LA_1RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
