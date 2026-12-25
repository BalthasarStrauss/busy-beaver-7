(* RRBA7_374.v — 5 machine-checked BB(7) RRBA proofs (shard 374) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_374_00 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LE_1LE1RD_1RF1LC_0LG0RF_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_374_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0RA_1LE---_1LF1RE_1LA0LF_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_374_02 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RF_1LE0LD_1RC0LD_1RG1RA_1LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_374_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RG_0RG1LB_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_374_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LD_1LA1RB_1RB1RF_0RG---_0RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
