(* SBC7_17342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17342_00 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RE_0LE0RA_0LA0RF_1LG---_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17342_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB---_0LD1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17342_02 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB---_0RE1RE_1LF0RA_1LG0LD_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17342_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB1RF_0LD1LE_1LB0LD_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17342_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB1RF_0LD1LE_1LB0LD_---0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17342_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB1RF_0LD1LE_1LB0LD_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17342_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0LC_1LB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17342_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0LF_1LB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17342_08 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0RG_1LB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17342_09 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0RF0LC_0LC1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17342_10 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0RF0LC_1RD1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17342_11 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_1RD0LF_1LB0LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17342_12 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_1RD0LF_1LB0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17342_13 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0LA_0LF1LE_0RE0LC_0RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17342_14 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0LA1LE_1RB0RF_0LF0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
