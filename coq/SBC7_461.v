(* SBC7_461.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 461) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_461_00 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LD_1LE1RG_1RB1LC_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=010011 d1a=01 *)
Lemma sbc7_461_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LB0LD_1LE1RA_1RF0LC_1RG0RE_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_461_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LB1RD_1LE0LD_1RG1LC_0RD0LA_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_461_03 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RB_1LE0RE_1RF0LC_0LC0RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_461_04 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE0LF_1RF1LD_0RG0LB_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_461_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE0LF_1RF1LD_0RG1RD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_461_06 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE0RA_1LC1LB_0RG1LC_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_07 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1RE0RA_1LF0LC_0RD0LF_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_461_08 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RG_1RE0LF_1LD0RG_1RA0LG_0LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE0LE_1RF1LC_1LC0LG_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_10 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE0LE_1RF1LC_1LC0LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_11 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE0LE_1RF1LG_1LC0LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_12 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_13 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_461_14 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LG1RB_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
