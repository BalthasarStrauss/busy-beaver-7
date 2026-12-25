(* RRBA7_573.v — 5 machine-checked BB(7) RRBA proofs (shard 573) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_573_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LE1LC_1RF0LE_1RG---_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_573_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_0LG1RE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_573_02 : ~halts (TM_from_str "1RB---_1LC1RA_1RD1LC_1RB1RE_1RD1RF_1LG0RD_1RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_573_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1LE1RE_0RG1LF_1RA0LF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_573_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LE0LD_1RA1LF_0LC0RB_1RD1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
