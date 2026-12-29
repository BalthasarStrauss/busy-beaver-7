(* SBC7_6914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6914_00 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LD_0RE1RF_1LF1RA_0LC---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6914_01 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6914_02 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6914_03 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6914_04 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LE_1LE0RF_1LC0LE_1RA---_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6914_05 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LE_1LE0RF_1LC0LE_1RA---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_6914_06 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1LB_1LE1RD_1RD0LF_---1LA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6914_07 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RF_0RB1LE_0LG0RC_0RE1LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=11 d1=00 d1a=1 *)
Lemma sbc7_6914_08 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD0LB_1RE0LF_1LD1LA_0LD1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1] [0;0] [0;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6914_09 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD0LC_0LE0LC_1LF---_1RG1LD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_6914_10 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD1LF_1LE0RA_1LF0RB_1RA1LD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=11 d1=00 d1a=1 *)
Lemma sbc7_6914_11 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD1RB_1RE0LF_1LD1LA_0LD1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1] [0;0] [0;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6914_12 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LC0LD_1RE1LD_1LA1RF_1RE0RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6914_13 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RD_1RB1LE_0RF1LE_---0LC_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_6914_14 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RF_1RB0LE_0LC1LF_0RD0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
