(* SBC7_18153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18153_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1RD_1LA1RE_0LC0RF_1RD1RG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18153_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LA1RA_1RE1LE_0RB0LG_0RE0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18153_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LA1RA_1RE1LE_0RB0LG_0RE1LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18153_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE0RA_0LB1LG_0RC---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18153_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RE1RD_0LB1LA_1LA1RB_1RG---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_18153_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF1RA_1RF1LE_0LB0LB_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18153_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0LD_0RE1LB_1RA0RF_0RF1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18153_07 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF0RA_0LE0LB_1RF0LG_1LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18153_08 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF0RA_1LE1RC_0LB0LF_0RE1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18153_09 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RE_0RG1LC_1RF1LA_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18153_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_0LE1RD_1RA1RC_1RC1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18153_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_0RB0LE_0RG0LF_1RD0LA_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18153_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RC_1LE1RG_1RC1LF_1RE0LD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18153_13 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RG_1LE0RF_0LC0LA_1RC1RB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18153_14 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA1RE_1LB1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
