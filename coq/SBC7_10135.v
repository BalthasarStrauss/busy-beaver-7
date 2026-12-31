(* SBC7_10135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10135_00 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RD1LC_1RE0LE_1LF0RC_1LB0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RA_1LD1RC_1LE0RE_1RF0LC_1RB0RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10135_01 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_0LF1RA_1LG1RF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10135_02 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RA_1RB0LE_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10135_03 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RA_1RB0LE_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10135_04 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RA_1RB0LE_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10135_05 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RA_1RB1RA_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10135_06 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RF_1RB0LE_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10135_07 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RF_1RB0LE_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10135_08 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE0RD_0RC---_1LF1RF_1RB0LE_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10135_09 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE1LD_0LE0LF_0RF1RC_0RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10135_10 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE1LD_1LB0LF_0RF1RC_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10135_11 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE1LD_1LB0LF_0RF1RC_0RA0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10135_12 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RE1LD_1LB0LF_0RF1RC_0RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10135_13 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA0RD_1LE---_1RE0RF_0RG1LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA0LD_1RE---_1LE0LF_0LG1RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10135_14 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA1RD_0LD1RE_0RF---_0RG1LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA1LD_0RD1LE_0LF---_0LG1RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
