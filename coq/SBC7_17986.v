(* SBC7_17986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17986_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0RD_0RB1RF_1RD0LE_1RG0RA_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17986_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LF1LD_0LE0RB_1RD1LB_1RD0RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17986_02 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LC1RD_1RF0RB_0RG0RE_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17986_03 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RB_1LE0RG_1RC0LF_0LG1RA_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17986_04 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_1RE1RA_1LF1RA_0LC1LG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17986_05 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RE_0LE0LG_1RA1LF_0LD0RF_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17986_06 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RG_0LE0RF_1RG1LF_0LD1RG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17986_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0RE1LC_1RG1LF_0LG0LD_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17986_08 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LB_0RE0RA_0LF0LE_1LG0LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17986_09 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1LC_1LE1RG_1RB1LF_0LD0LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [1;1;0] [0] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17986_10 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RG_1LE1LB_1RB1LF_0LD0LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17986_11 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LE_1RE1RA_1LF1RA_0LG1LB_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17986_12 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LB_0LE1RD_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17986_13 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RA_1RE0RG_1LF1RB_1LD0LG_0LG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17986_14 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RA_1RE0RG_1LF1RB_1LD0LG_0LG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
