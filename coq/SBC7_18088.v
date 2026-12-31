(* SBC7_18088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18088_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_0LB1RF_1RF---_0RB0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18088_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0RE_1RF0LD_1RD1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18088_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_0RG0RA_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18088_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LB1LE_1LG1LF_0RA0RB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18088_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0RD1LE_1RG1LF_0RA0RB_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18088_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RE_1RA1RE_1LA0RB_0RG0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18088_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RE_1RA1RE_1LA0RB_1RG0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18088_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RE_1RD1RE_1LA0RB_0RG0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18088_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_0LE0RF_---1RC_1RC1RG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18088_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LB_0RE0LE_0RF0LF_1LA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18088_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1RB0LE_1LG0RF_0LG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18088_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_0RE1LD_1RG---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18088_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA1LE_0RG0RA_1RG---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18088_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RC0LE_1LG1LF_0RA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18088_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_0LE0LA_1RE0RC_1RB1LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
