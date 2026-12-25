(* RRBA7_672.v — 5 machine-checked BB(7) RRBA proofs (shard 672) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_672_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA1LD_1RD0RA_1RG1LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_672_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_672_02 : ~halts (TM_from_str "1RB1LA_0LC1RG_0RE1RD_1LE---_0RF0LE_1LG1RD_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_672_03 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RB_---1RE_1RF1LE_1LE1RG_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_672_04 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RF_1LE1LD_0RB1LA_1LG0LE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
