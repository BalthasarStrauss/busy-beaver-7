(* SBC7_19170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19170_00 : ~halts (TM_from_str "1RB0RF_1RC1RA_1RD0LC_1LE1RG_1LC1RF_1LB0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19170_01 : ~halts (TM_from_str "1RB0RF_1RC1RB_0LD0RA_1LE1RD_0RD1LA_1RG0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19170_02 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RG_---1RE_0LC1LF_1LA0LE_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_19170_03 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RF_1LA0LE_1RG1LD_0RB0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19170_04 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RG_1LF0RE_---0RD_1LG0RG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19170_05 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD---_1RE0LA_1LA0LG_0RG1LD_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19170_06 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD0LC_1LE1RG_1LC1RF_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19170_07 : ~halts (TM_from_str "1RB0RF_1RC1RC_0LD---_1LF0LE_0RD1LD_1LG1RA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19170_08 : ~halts (TM_from_str "1RB0RF_1RC1RC_1LD0RF_1RA0LE_0LD1RC_1RG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19170_09 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0RA_1LD0LE_0LF1LE_1RG1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19170_10 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0RA_1LD0LE_0LF1LE_1RG1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19170_11 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RG_0LE0LF_0LA1RE_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19170_12 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RG_0LE1LF_0LA1RE_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19170_13 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RG_0LE1RC_0LA1RE_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19170_14 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0LE_1RF1LE_0RG0LC_0RA---_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
