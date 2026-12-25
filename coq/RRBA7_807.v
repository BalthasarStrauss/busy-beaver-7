(* RRBA7_807.v — 5 machine-checked BB(7) RRBA proofs (shard 807) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_807_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_0LE0LA_1LA0RA_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_807_01 : ~halts (TM_from_str "1RB0RC_0LA0LB_0LD---_1LE0RA_1RF1LG_0RG1RF_1LB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_807_02 : ~halts (TM_from_str "1RB0LE_0LC1RB_0LA0RD_1LE0LG_0LF0LG_0RA1LC_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_807_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LA_---0LB_0RA1RF_0RC0LG_0RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_807_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_1RA0LF_1LE1RA_1LB1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
