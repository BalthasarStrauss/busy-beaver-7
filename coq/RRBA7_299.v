(* RRBA7_299.v — 5 machine-checked BB(7) RRBA proofs (shard 299) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_299_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RA0LD_1RE1LD_1RF0RA_---1RE_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_299_01 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_1RE0RB_0RF1RF_1LG0RC_0LD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_299_02 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE---_1LA1LF_0LD0RG_1LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_299_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LG_1LF0RF_1RA---_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_299_04 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LF_1LA1LF_0LG0LD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
