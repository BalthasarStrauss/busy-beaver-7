(* SBC7_18090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18090_00 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0LD_0RB1RC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18090_01 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RE1LD_0RE0LG_0RA1RF_1LD---_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18090_02 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1RB_0RB1LA_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18090_03 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1RB_0RB1LA_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18090_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LD_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18090_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LG_1LF1RG_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18090_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LG_1LF1RG_0LA0RB_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18090_07 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_1LD0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18090_08 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0RB_1LA0RE_1LG0RF_0LE---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18090_09 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD0RA_0RE1LB_1LF---_1RA1LG_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18090_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1LD_1LA1RD_1RF1RB_---0RG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18090_11 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RA_1LA1LD_1RF1LB_---0RG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18090_12 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1RA_0LE0RC_1RG0LF_1LE1RF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_18090_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD0RD_0LE0RA_1LA1RE_0RG---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18090_14 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RD_1RE1LB_1LF0RG_---0LA_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
