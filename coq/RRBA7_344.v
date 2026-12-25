(* RRBA7_344.v — 5 machine-checked BB(7) RRBA proofs (shard 344) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_344_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LD0RB_1RE0LD_1RF1RG_1LA1RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_344_01 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RB_0LE0LF_1RA0LD_1RE0RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_344_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LC0LD_1RE0LA_0RF0LC_0RB1RA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_344_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1LF0LE_0RB0LD_1RB0RD_0RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_344_04 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1LA0LA_---1RF_0RG1RB_0RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
