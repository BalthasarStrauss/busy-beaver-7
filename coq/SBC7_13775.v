(* SBC7_13775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_13775_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RA_0LE---_1LG1LB_1LE1RG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_13775_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RA_0LE---_1LG1LB_1RG1RG_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13775_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RG_1LA0RE_0LC---_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13775_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RG_1LA0RE_0LC1RF_0LA1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13775_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RG_1LA1RE_1LA---_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13775_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RA_1LE1RD_1RF0LA_0LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13775_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RF_0LF0RE_1LC---_1RD1LA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13775_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RF_0LF1RE_1LA---_1RD1LA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13775_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RF_0LF1RE_1LA---_1RD1LA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13775_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1LB_1LF0RE_1RD0RA_1LA1LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13775_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0LB_1LE1RA_0LF0RA_1RC1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13775_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0LB_1LE1RA_0LF0RA_1RC1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13775_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0LB_1LE1RA_1LF0RA_0RC0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13775_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RA_1LE0RF_1LA0LD_1RG---_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13775_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_1RE0LB_0RF1LB_0LB1RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
