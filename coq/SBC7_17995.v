(* SBC7_17995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17995_00 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0RD_0LE0RF_1RF0LF_0RG1RD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_17995_01 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_17995_02 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LG0RE_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17995_03 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RG_0LE0RA_1LF0RE_1RD0LC_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17995_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RF_0LB1LE_0RG1RC_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17995_05 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RG_0LE1RF_0LB1LC_0RC1RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17995_06 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LC_1RE0LF_0LB1RF_0RA0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17995_07 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RG_1LE0RC_1RB0LD_0LA1LF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17995_08 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_1RB0LE_0LC0RF_0LB0LG_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17995_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LA1LE_0LF0RF_1LD0LC_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17995_10 : ~halts (TM_from_str "1RB---_1RC1RD_0LD1RE_1RG1LC_1RA0RF_0LC0RG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17995_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1LF_0RE0LD_1RF1RA_0LC1RG_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_17995_12 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LC0LE_1LF1RB_0LG0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17995_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RE_1RA1RE_1LF0RB_---0LC_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17995_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_1RA1RE_1LD0LC_1LE0RB_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
