(* SBC7_16881.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16881) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16881_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RG1LD_1RE1RA_---0LF_1RA1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16881_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RG1LD_1RE1RD_---0LF_1RA1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_16881_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RD_0LE1RE_1LC0RF_1LD0RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0;1;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16881_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_1RE1RC_1LF1RG_0RG0LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16881_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_1RE1RD_1LF1RG_1LA0LC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16881_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RD_1RE0RG_0LE0LF_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16881_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LC1RD_1RE0RG_0LE0LF_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16881_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_0RG0LE_1RF1LE_0RA1LC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16881_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0RF_1RA1LE_0LC0RC_1LE0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16881_09 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE1RA_0LF0RG_0LA0RE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16881_10 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE1RA_0LF0RG_0LG0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16881_11 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE1RA_0LF0RG_1RE0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16881_12 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RB_0LE0RA_0RF0LF_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16881_13 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RB_1LE0RF_1RF0LE_1RG0LA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16881_14 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1LF_1LE1RA_0LF0RG_0LA0RE_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.
