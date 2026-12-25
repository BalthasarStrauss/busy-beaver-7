(* RRBA7_144.v — 5 machine-checked BB(7) RRBA proofs (shard 144) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_144_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_0LG0RD_1LC---_1LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_144_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LG_1LE1RE_1LC1LF_---0LA_1LG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_144_02 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD0LC_1RE1LC_1RA0RE_1RG1LA_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_144_03 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RA_1RE0RG_1LF1RC_1LC0LF_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_144_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0LE0LD_1RF0RC_1RG1LF_0RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
