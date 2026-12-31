(* SBC7_18049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18049_00 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1RE0LE_0LF0LC_0LA1LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18049_01 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RD_0RE0RA_0LF0LF_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18049_02 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_0RE0RA_1RF0RC_0LG1RD_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18049_03 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18049_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RE_1RE0RB_1RF0LF_0LG0LD_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F C [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_18049_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_0LE1LB_1RA0LF_0LB0LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18049_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_0LE0RF_1RG0RF_1LC1RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18049_07 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_0LE1RD_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18049_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_1LE0RA_0RF0LD_0RC1RG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18049_09 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RF_1LE0RA_0LF0LB_1RG0LB_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18049_10 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RF_1LE0RA_0LF0LD_1RG0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18049_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LE_0RC1LD_0LF0RA_1RG1RC_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18049_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE1LE_1RF0LF_0RG0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18049_13 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_0LG0RG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18049_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1LE1RA_1LC1RB_1RE0RE_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
