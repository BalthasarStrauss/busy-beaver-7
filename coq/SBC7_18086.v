(* SBC7_18086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18086_00 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_1RB0LE_1RE1RF_1LG---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18086_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LD0RG_1RF0LE_1LD1RE_---1RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18086_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RG_0LG1LE_0RA0LF_1LD---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18086_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0LG_1RF---_1RD1RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18086_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF1RG_0RB1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18086_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LF_1RB0LE_1LC0LE_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_18086_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LG1LF_0RA---_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18086_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RF_0LE0LA_1RE0RC_1RB1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18086_08 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LB---_1RF1RE_0RF0LE_1RG0RE_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18086_09 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RF_0LA1LE_---0RC_1RG1LA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18086_10 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RF_0LA1LE_---0RC_1RG1LA_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18086_11 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RG_0LA0RB_1LF0RC_0RA0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18086_12 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA0LE_---1LD_1RG0RC_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18086_13 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA1LE_1LG0RA_1RE0RC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18086_14 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LG_0RF1RB_0LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
