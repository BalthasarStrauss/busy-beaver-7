(* SBC7_120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_120_00 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC1LA_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_120_01 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LF_0RE0LG_1LF1RA_0LC0LG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_120_02 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LF_0RE0LG_1LF1RA_0LC1RD_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_120_03 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RB_1LE0RC_1LG0LF_1LE0LF_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_120_04 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LG_1LE1RD_0LF0LD_0RB0RA_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_120_05 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LD_1LE0LF_1LC0LA_0RA0LG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_120_06 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LD_1LE0LF_1LC0LA_0RA1LG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_120_07 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LE_0LD0RE_1LF0RA_0LG1LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_120_08 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LE_1LE0LG_0LF0RG_1RC0LC_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_120_09 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_0LF0LE_0RG1RD_1RE1LD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_120_10 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LF_0LE0RA_0RG0LF_1LC1RF_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_120_11 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LC1RA_1LF0LG_0LE0RF_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_120_12 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LC1RA_1LF0LG_0LE0RG_0LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_120_13 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LA_0RD0LF_1LG1RD_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_120_14 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LB_1RE0LG_1LF0RA_0RE0LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
