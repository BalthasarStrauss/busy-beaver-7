(* RRBA7_149.v — 5 machine-checked BB(7) RRBA proofs (shard 149) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_149_00 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RE_1LB0LD_1RF0RC_1RB---_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_149_01 : ~halts (TM_from_str "1RB0RC_1LC1LB_0RD0LC_1RE1RG_1RF1RE_1RA1LF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_149_02 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1LB0LE_1LG0RF_0LD---_0LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_149_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_149_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_0LE---_0RF0RA_1LG0LA_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
