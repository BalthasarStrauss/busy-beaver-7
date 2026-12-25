(* RRBA7_166.v — 5 machine-checked BB(7) RRBA proofs (shard 166) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_166_00 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0LA_0LE---_0RE1RF_1LB0RG_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_166_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA1RD_0RB1RE_0RF---_1RG0LC_1LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_166_02 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD1LC_1LE0RA_1LF0LF_1RA0RG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_166_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RG_1RF1LC_0RB---_1RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_166_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RC1LD_1RA1LB_0LE1RF_1RD0RA_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
