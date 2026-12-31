(* SBC7_12138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12138_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_1LB0LF_1LE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12138_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_1LG0LF_1LE0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12138_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_1LG0LF_1LE0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12138_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1LC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12138_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1LE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12138_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1RE_1LF---_1LG0RG_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12138_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RF_1RG0LE_0LA1LE_1RD0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_12138_07 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RG_1RA1LE_---0LF_1LG0LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12138_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RG_1RA1LE_1RE0LF_1LE0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_12138_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD---_1LE0LG_1LF0RB_1RG0LD_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12138_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RG_1LC0LE_1LA---_0RB1LG_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12138_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RG_1LE0LF_1RD---_1LD0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12138_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_0LA0LE_1RA0LC_0RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_12138_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_0LA0LE_1RA1LF_0RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12138_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
