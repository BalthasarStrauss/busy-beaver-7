(* RRBA7_887.v — 5 machine-checked BB(7) RRBA proofs (shard 887) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_887_00 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RG_1LA0RE_0RA1RD_---0LE_0RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_887_01 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD0LD_1LE1RD_1LA1LF_1LE0LE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_887_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0RG_1RF0RB_1RD0RA_1LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_887_03 : ~halts (TM_from_str "1RB---_1RC0LC_0LD1RA_1RE1LD_1LG1RF_1RD0RE_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_887_04 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD0RC_1LE0LG_0LA1LF_1LB0LE_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
