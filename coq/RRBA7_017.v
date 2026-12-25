(* RRBA7_017.v — 5 machine-checked BB(7) RRBA proofs (shard 17) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_017_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0LD_0LB0LA_1RB0RG_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_017_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_0LE1RA_1LF0RA_0LC0LE_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_017_02 : ~halts (TM_from_str "1RB---_1LC1LF_0RE1RD_1LF0RC_1LB1RE_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_017_03 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0RD_0RG1LE_0LF0LC_0LD0LF_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_017_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RA_1RF1RG_1RF1LG_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
