(* RRBA7_741.v — 5 machine-checked BB(7) RRBA proofs (shard 741) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_741_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LC0LD_1LE1LC_1RA1RE_1LA---_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_741_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE---_1LA1LF_0LD0RE_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_741_02 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0RD_0RF0LE_1LD1LE_1LG1RG_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_741_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF1RC_1LA---_0RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_741_04 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LE1RD_---1LA_1RF0LA_0RG0RF_1RB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
