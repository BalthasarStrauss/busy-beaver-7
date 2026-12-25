(* RRBA7_1249.v — 5 machine-checked BB(7) RRBA proofs (shard 1249) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1249_00 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_1LB0LG_1RD0RE_0LC0LB_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1249_01 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD1LA_1RA0LA_0RF1LG_0LB0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1249_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0RG_1RA1RF_1RG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1249_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB1LG_1LD0LD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1249_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LA0RG_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
