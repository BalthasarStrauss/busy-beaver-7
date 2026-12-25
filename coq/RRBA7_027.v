(* RRBA7_027.v — 5 machine-checked BB(7) RRBA proofs (shard 27) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_027_00 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RG_1RE1LD_1LB1RF_1RE0RE_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_027_01 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RE_1RE0RA_1LF0RC_1RA0LG_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_027_02 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_1LE1RF_1LC0LE_1RG0RD_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_027_03 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RB_0LE1LD_0LF0LG_0RA1LE_0LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_027_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RA_1RB0LE_0LD0LF_1LG0RF_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
