(* SBC7_459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_459_00 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LC0LE_1RF1LE_0RB1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_459_01 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_0LE0RF_1RA1LF_0LD1LC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0010 d1a=0001 *)
Lemma sbc7_459_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RA_0LE1LG_1LD0LF_1RG1LD_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;0;1;0] [1;0;1;0] [0;0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_459_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LD_1LG1RD_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_459_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LE_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_459_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_0LE0LD_1LG1RF_0RD0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_459_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_0LE0LE_1LG1RF_0RD0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_459_07 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RD_0RE0RA_0LF0LD_1LG1RD_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_459_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RG_1LE1RG_1RB1LF_0LD0LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_459_09 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RG_1LE1RG_1RB1LF_0LD0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_459_10 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_1RE1LB_1RF1LB_0RG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_459_11 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_1RE1LB_1RF1RC_0RG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_459_12 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LE_1RE1RA_1LF0RA_0LG1LB_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_459_13 : ~halts (TM_from_str "1RB---_0RC0RC_0RD1LA_1RE0LF_1LD0LG_0LE0RB_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_459_14 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LE_1RE1LG_1LF1RA_0LC1LB_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
