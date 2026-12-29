(* SBC7_1962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1962_00 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LC_1RG0LF_1LD0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1962_01 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LC_1RG1LF_0RA0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1962_02 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LE_1LA0LF_0RD0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1962_03 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LE_1LA1LF_0RD0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1962_04 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LF_0RA0LF_1LA0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1962_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LF_1LA0LF_0RD0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1962_06 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LF_1LA1LF_0RD0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1962_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LF_1RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_1962_08 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LE_0LA0LC_1RE1RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1962_09 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RC_0RC0RE_0RB0LF_1LA1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1962_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0LE0RB_0RG0RF_0LC---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1962_11 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0LE1LE_0RG0RF_0LC---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1962_12 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0RC1LF_1LD0RA_0LA0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_1962_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0RC1LF_1LD0RA_0LA0LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [1;1;0;1;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_1962_14 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0RC1LF_1LD0RA_0LA0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.
