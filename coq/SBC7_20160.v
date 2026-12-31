(* SBC7_20160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20160_00 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RF_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20160_01 : ~halts (TM_from_str "1RB1RD_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RF_0LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20160_02 : ~halts (TM_from_str "1RB1RD_0RC1RC_1RD0LG_1LE0RF_0LA0LE_1RC1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20160_03 : ~halts (TM_from_str "1RB1RD_0RC1RD_0LD---_1RE0LG_0LF0RA_1LD1RF_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20160_04 : ~halts (TM_from_str "1RB1RD_0RC1RD_0LD---_1RE0LG_0LF0RA_1LD1RF_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20160_05 : ~halts (TM_from_str "1RB1RD_0RC1RD_0LD---_1RE0LG_1LF0RA_0RD1LA_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20160_06 : ~halts (TM_from_str "1RB1RD_0RC1RD_0LD---_1RE0LG_1LF0RA_0RD1LB_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20160_07 : ~halts (TM_from_str "1RB1RD_0RC1RD_1RD---_1LE0RE_0RG0LF_0LA0LD_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20160_08 : ~halts (TM_from_str "1RB1RD_0RC1RE_0LD---_0RE0LG_1RF0RC_1LD1RD_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_20160_09 : ~halts (TM_from_str "1RB1RD_0RC1RE_0LD0RF_1LE1RB_0LF0LC_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_20160_10 : ~halts (TM_from_str "1RB1RD_0RC1RE_0LD0RG_1LE1RB_0LF0LC_1RC0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [0] [1] [0;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20160_11 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD0RA_0LE---_0LG0LF_0LB0RC_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20160_12 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD1RD_0RE0LG_1RC0RF_0LD---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20160_13 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD1RD_0RE0LG_1RC0RF_1RC---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20160_14 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD1RG_0LE0LF_1RE1RF_1LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
