(* SBC7_7410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7410_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7410_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7410_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_1LC0RF_1RA0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_1LC0RF_1RA0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_1LD0RF_1RA0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7410_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_1LD0RF_1RA0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7410_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RC0LB_0RE---_0RF0LA_1RG0RE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7410_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RC0LB_0RE---_0RF0LG_1RG0RE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_7410_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RC0LB_0RE---_0RF0LG_1RG1RE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_7410_14 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_0RA---_0RF1LG_1LG0RA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_0LA---_0LF1RG_1RG0LA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;1;0;1;1;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.
