(* RRBA7_891.v — 5 machine-checked BB(7) RRBA proofs (shard 891) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_891_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RA0LD_1LE1LG_0RA1RC_0LG---_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_891_01 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE1RG_1LF0RC_0LA0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_891_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1LD_0RB1RG_0LE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_891_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF0LG_1RA0RF_0RC1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_891_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LE1LD_0RB1LA_1RF0RG_0RD0LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
