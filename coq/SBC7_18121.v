(* SBC7_18121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18121_00 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LB_1RE0LF_0LB1RF_0RA0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18121_01 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RF_0RB0LE_1LF0RB_0RG0LE_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18121_02 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LA1LE_0LC0RF_0LE0LC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_18121_03 : ~halts (TM_from_str "1RB---_1RC1RC_0RD0RD_1RE1RA_1LF0RC_1LB0LG_0LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18121_04 : ~halts (TM_from_str "1RB---_1RC1RC_0RD1RC_1RE1RF_0LF0RA_1LG0RE_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18121_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RE0LD_1RF1RA_0LG0LG_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18121_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RG0LE_1LF1LF_0LC1RD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18121_07 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18121_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LG_0RF0LE_1LD1RE_1RG1LA_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18121_09 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_1RA1RE_0LF0RB_0LD1LF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18121_10 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RA_0LB0LE_1RA0RF_1LC1RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18121_11 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_1RA1RE_1LD0LC_1LE0RB_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18121_12 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LC_0RE0RC_1RF1RB_0LB1LG_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18121_13 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_0RE1LE_1RB0LF_1LA0LD_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18121_14 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LF_1RB0LE_1LA0LF_0RD1LD_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
