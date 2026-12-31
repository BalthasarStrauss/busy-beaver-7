(* SBC7_18877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_00 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RD_0RF0LE_1LG0LC_0LA0RB_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_01 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RG_1LE0RB_0RF0LE_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18877_02 : ~halts (TM_from_str "1RB0RB_1RC0LD_0LD0RG_0LG1LE_1RF1LA_1RA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_03 : ~halts (TM_from_str "1RB0RB_1RC0LD_0LD1LF_0LG1LE_1RF1LA_1RA0RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_04 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_0RF0LE_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18877_05 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RF_1LE1RB_0LB1RA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18877_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RD_0RE0LD_1RF1RG_1LB0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18877_07 : ~halts (TM_from_str "1RB0RB_1RC0LG_0LC1RD_0RE---_1LF1RB_0LB1RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18877_08 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0RE_1RA0LE_1RB1LF_0RF0LC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_09 : ~halts (TM_from_str "1RB0RB_1RC0RD_0RD1LE_1LE1RF_0LF---_0RG0LC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_10 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA1RC_1LE1RF_0LF---_0RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_11 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LF0LF_1LB0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_12 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LF0LF_1LB1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_13 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LF0RD_1LB0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18877_14 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LG0LF_0RE---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
