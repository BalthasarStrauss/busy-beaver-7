(* SBC7_12051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12051_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RF0LD_1LE1LC_1RB1RA_1RE1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12051_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LA1RD_0RG0RE_0RB---_1RD1LG_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12051_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LB_1LE1LD_1RA---_1RB1RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12051_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LB_1LE1LD_1RA---_1RB1RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=100 d1a=- *)
Lemma sbc7_12051_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LC_1LE1LB_0RA---_1LF1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=100 d1a=- *)
Lemma sbc7_12051_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LC_1LE1LB_0RA---_1RE1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12051_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD1LC_1RE0LB_0RA0RA_0RG0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_12051_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LG0LD_1LE0LD_1RA0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_12051_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LG0LD_1LE1LG_1RA0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12051_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE0LF_0LB---_0RG1LE_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12051_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB0LF_0RG---_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12051_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1LF_0RG---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12051_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1LF_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12051_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_12051_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.
