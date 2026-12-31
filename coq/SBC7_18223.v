(* SBC7_18223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18223_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RE_0LG0LE_1RB1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18223_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RE_0LG0LE_1RB1LF_0RF0LC_0RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18223_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RE_0RG0LE_1RB1LF_0RF0LG_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1001 *)
Lemma sbc7_18223_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RE_1LG0LE_1RB1LF_0RF0LC_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18223_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RE_1RG0LE_1RB1LF_0RF0LC_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18223_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RF_1RB0LE_0LG1LF_1LA0LC_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18223_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RF_1RF0LE_0LG1LF_1LA0LC_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18223_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0RE0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18223_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LF0RE_1RA1LD_0LE1LD_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18223_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LF0RE_1RA1LD_0LE1RF_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18223_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_1RA0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18223_11 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RB_1RE1RG_1LF1RE_0LA0LE_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18223_12 : ~halts (TM_from_str "1RB---_1RC0RD_0LB1RA_1RE0LG_0LF0RB_1LD1RF_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18223_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1RE_1LE0LF_1LD1RE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18223_14 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RB_0RE0RC_1RF0LF_1LE1LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
