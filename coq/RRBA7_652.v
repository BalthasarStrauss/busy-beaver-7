(* RRBA7_652.v — 5 machine-checked BB(7) RRBA proofs (shard 652) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_652_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RA_0LE0LD_1RE0RC_0RD1RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_652_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RG_1RF1LD_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_652_02 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_---1RE_1LF1RC_1LG1RF_0RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_652_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA1LG_1LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_652_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LB_1LF1RE_0RC0LE_0LA1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
