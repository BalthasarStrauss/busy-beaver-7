(* SBC7_20338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20338_00 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_1RC0RE_0RC1LF_0LG---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20338_01 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RF_1LB0LE_1RG1LD_0RB0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20338_02 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD1LA_1LF1LE_0RA0LC_1RG---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20338_03 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD1LE_1LE1RB_0LB0RA_0LG---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20338_04 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LC0LD_1RA0LE_1LD1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20338_05 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20338_06 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE1LE_1LB0LE_0RC0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20338_07 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE1LE_1LB0LE_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20338_08 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LE1LE_1LB0LE_0RC1LG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20338_09 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0RF1LE_1LB0LE_0RC1LG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20338_10 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0RG0LE_1LD1RF_0LD---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20338_11 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_1RB0LE_1LG0LC_1RC---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20338_12 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_1RD1LE_1LB0LE_0RC0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20338_13 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_1RD1LE_1LB0LE_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20338_14 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_1RD1LE_1LB0LE_0RC1LG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
