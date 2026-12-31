(* SBC7_13559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13559_00 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13559_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1RD1RG_1RE0LF_1LD0RA_0RE1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13559_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RB_0LF0RE_1LC1RA_1LG1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13559_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13559_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13559_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13559_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LF1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LF1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_1LG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB1RF_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13559_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB1RF_0LG1LF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
