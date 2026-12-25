(* RRBA7_2227.v — 5 machine-checked BB(7) RRBA proofs (shard 2227) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2227_00 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LC_1LE0LA_1LA1LF_0RG0LG_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2227_01 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RD_1LE1RD_0LA1LF_1LG0LE_0RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2227_02 : ~halts (TM_from_str "1RB---_0LC0LB_0LE1LD_1LA0LD_1LF1LE_1RG1RF_1RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2227_03 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RD1RC_1RE---_1RF1RE_1LB1LG_0RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2227_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1LF1RC_1LG1LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
