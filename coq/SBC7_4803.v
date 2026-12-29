(* SBC7_4803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4803_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_0LC1LF_1LD---_0LG0LE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE0RD_0RC1RF_1RD---_0RG0RE_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_4803_01 : ~halts (TM_from_str "1RB0RA_1LC1LA_1LG0RD_---1RE_0RF0RG_1LE0LC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_02 : ~halts (TM_from_str "1RB0RA_1LC1LC_0LF1RD_0RA0RE_1LC0RG_1RD0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_4803_03 : ~halts (TM_from_str "1RB0RA_1LC1LC_0LG1LD_0RE1RA_0LB1RF_---0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_04 : ~halts (TM_from_str "1RB0RA_1LC1LC_0LG1RD_0RA0RE_0LF0RF_0RB---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_05 : ~halts (TM_from_str "1RB0RA_1LC1LC_0LG1RD_0RA0RE_1LF0RF_0RB---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_06 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LF1RD_---0RE_0RF0RC_1RG0LB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_07 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LF1RD_---0RE_0RF0RC_1RG0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_08 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LF1RD_---0RE_1RF0RC_1RG0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4803_09 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LF1RD_---0RE_1RF0RC_1RG0LB_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4803_10 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG0LD_0RE0RF_1RD---_1RG0RC_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4803_11 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_0RF0RC_0LB0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4803_12 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_0RF0RC_0LB0LE_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4803_13 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_0RF0RC_0LB0LF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4803_14 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LG1RD_---0RE_0RF0RC_1LE0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
