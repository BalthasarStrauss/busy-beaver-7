(* SBC7_11994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11994_00 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LE0LD_0RA0RG_0LF1RE_1RG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11994_01 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LE0RD_0RA0LB_1RD0LG_0RC---_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=- *)
Lemma sbc7_11994_02 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LE1LD_0LB0RE_0RA1RD_---1RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=- *)
Lemma sbc7_11994_03 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LE1LD_0LB0RE_0RA1RD_---1RG_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11994_04 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RA0RD_0LF0LE_1LD1RE_0RC0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11994_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_0LF0RA_0RA1RC_1LC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11994_06 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1LF0RA_0RA1RC_1LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=01 *)
Lemma sbc7_11994_07 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD1LD_0LB0RE_0RA1RD_---1RG_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11994_08 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD1RC_0LE1LD_1RF1LB_1RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_11994_09 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE0LD_0LB1LG_0RA0LA_1RC0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_11994_10 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE0LD_0LB1LG_1LA0LA_1RC0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11994_11 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE1LD_0LC1LE_0RA0LE_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11994_12 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE1LD_0LC1RF_0RA0LE_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11994_13 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE1LD_0LC1RF_0RA1RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11994_14 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE1LD_0LC1RF_0RD1RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
