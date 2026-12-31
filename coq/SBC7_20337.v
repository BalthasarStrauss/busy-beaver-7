(* SBC7_20337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20337_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RE1RE_1LF0RA_1RE0LG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20337_01 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0LF_1LE0RC_1RA1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20337_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0LF_1LE0RC_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20337_03 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD1LG_0RE1RE_1LF0RA_1RE0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_20337_04 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB0RD_0RE1RD_1LF1RA_0LG---_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_20337_05 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LC0RD_0RE1RD_1LF1RA_0LG---_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20337_06 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0RA_0RC1LE_---1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20337_07 : ~halts (TM_from_str "1RB1RF_1RC0RE_0LD---_1LA1LD_0LB1RF_0RG0LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20337_08 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_0LG0RE_0RC1LF_0LG---_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20337_09 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_0LG1LB_0RC0LF_0RC---_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20337_10 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_0RE0RE_0RC1LF_0LG---_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20337_11 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_1LB0LD_0RG1LF_0LD---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20337_12 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_1RC0RE_0RC1LF_0LG---_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20337_13 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_1RC0RE_0RC1LF_0LG---_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20337_14 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RA_1RC0RE_0RC1LF_0LG---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
