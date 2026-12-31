(* SBC7_17098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17098_00 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD1RE_0LA1LD_0RB0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_01 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_02 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_03 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LG0RE_1LE0RF_---0LC_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_04 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LG0RE_1LF---_0LA0RB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_05 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LG0RE_1LF---_1LF0RB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17098_06 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD0LF_0RE1RG_1LB0RD_0LB1LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17098_07 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1LC_1LE1RF_0LB---_1RA0RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17098_08 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17098_09 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1RE_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17098_10 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17098_11 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LA---_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_12 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RA_1RG1RE_0LE1LF_0RB0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17098_13 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB---_0LE1LE_1RF1RB_0RG1LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17098_14 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RA_1LB1LD_1RF1RG_0RB0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
