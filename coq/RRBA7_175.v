(* RRBA7_175.v — 5 machine-checked BB(7) RRBA proofs (shard 175) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_175_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RE1LD_1LB0LG_1LA1RE_1LE0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_175_01 : ~halts (TM_from_str "1RB1LG_1LC0LG_1LE1LD_1LB1LE_0RF0LC_---0RA_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_175_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LD_1LB0LE_0LF---_0RG1RF_0RA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_175_03 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD---_1LE0LB_0LG1LF_1LD1RB_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_175_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE0RG_1RF1RG_0RB1RD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
