(* SBC7_16590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16590_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1RE0RA_1LC1LF_0RC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16590_01 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1RE0RF_1LC1LB_1RA---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16590_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1RE1RF_1LC1LB_0LB---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16590_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LF_1RE0RA_1LC0RE_1LC0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16590_04 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LF_1RE0RG_0LC---_1LC1LB_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16590_05 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LG_1RE---_1LF1LA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16590_06 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD1LF_1RE---_1LF1RA_1LG0LC_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16590_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD1RB_0LE1LA_0RF0LF_1LC0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16590_08 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD1RB_0LE1RA_0RF0LF_1LC0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16590_09 : ~halts (TM_from_str "1RB1RA_0RC1LD_0LD1RG_0RE0LD_1LF---_0LA0RB_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16590_10 : ~halts (TM_from_str "1RB1RA_0RC1LD_0LD1RG_0RE0LD_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16590_11 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LA1RE_---0LE_0RG1LF_0LA1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16590_12 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RE_0LA0LE_0RF0LB_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16590_13 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RF_0LA0LE_---0LB_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16590_14 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RF_0LA0LE_---0LB_0RG0RD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
