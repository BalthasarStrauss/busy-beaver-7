(* SBC7_20343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20343_00 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD---_0LE0RA_1LF1RG_1RD0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20343_01 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD---_1LE0RA_0RF1LA_1RD0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20343_02 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD---_1LE0RA_0RF1LB_1RD0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20343_03 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD1LG_0LE---_1LF1RE_1RG0LC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20343_04 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD1RE_0LE---_1LF1LG_1RG0LE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20343_05 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RF_1LA0LE_---0LC_1LG0RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20343_06 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RC_1RE0LC_0LD1RA_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20343_07 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD0LE_0LC1RA_1LC1RE_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20343_08 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD0RC_0LE0LF_1LA0RD_0RB1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20343_09 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD0RE_0LE0LF_1LA0RD_0RB1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20343_10 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LC_1LE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20343_11 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LC_1RE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20343_12 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0LF_1LE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20343_13 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LE_1RA1LC_1LD1RC_1RC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;1] [1] [1;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20343_14 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LE_1RA1LC_1LD1RE_1RC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;1] [1] [1;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [1;0;1] 15000%N. Qed.
