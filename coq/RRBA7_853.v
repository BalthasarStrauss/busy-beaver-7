(* RRBA7_853.v — 5 machine-checked BB(7) RRBA proofs (shard 853) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_853_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RC_1RG1LA_1LF---_1LG0LB_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_853_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_0LD1LA_1RF1LG_0LA0RE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_853_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1RD0RB_0RF1LD_1RG0RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_853_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RE0RD_1RC1RB_0LF---_1LG1RA_1LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_853_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1RG_1RF0RB_1RD0RA_1RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
