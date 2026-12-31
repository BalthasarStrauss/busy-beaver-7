(* SBC7_12867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_00 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_1RE1RF_0RB1LF_0LA0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_01 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_1RE1RF_0RB1LG_0LA0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_0RG0RD_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_03 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_1RG0RD_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_04 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LD0RB_---0RF_1RG0RD_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0RF0RB_---0LC_1RG0RD_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_06 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_07 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB1LC_1RD1RG_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12867_08 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0LF_1RE1LD_0RF0LC_1RA0RG_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12867_09 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RF_1LD0LE_0LF1RD_1RA0RG_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12867_10 : ~halts (TM_from_str "1RB0LA_1RC0LD_0LB0LF_1RG1RE_1LA0RB_0RE0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12867_11 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0RE_0RC1LE_1RF0LA_1RG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12867_12 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0RE_0RC1LE_1RF0LA_1RG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12867_13 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1LD_0RB0LE_1RA1LA_1RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12867_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1LE_0RE1LA_1RF0RB_1RG0LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.
