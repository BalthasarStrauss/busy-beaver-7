(* SBC7_18497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18497_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1LA1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_01 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0LF_1LE1RB_0LB0RA_---0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0LF_1LE1RB_0LB0RA_0RD0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0LF_1LE1RB_0LB0RA_0RG0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18497_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RF_1LA0RB_0RA0LA_1RG---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RF_1LE1RB_0LB0RA_0LF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD1LF_1LE1RB_0LB0RA_---0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD1LF_1LE1RB_0LB0RA_0RD0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18497_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LE_1RB0LB_0LD0RF_1RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18497_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RD_1RB0LE_0RF1RG_0LC---_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18497_10 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RF_0RA1LA_---0LA_1RG0LD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18497_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RF_0RD1LA_---0LA_1RG0LD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18497_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RF_1RB1LA_---0LA_1RG0LD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18497_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD1RF_1RB1LD_0RC0LA_1RE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18497_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD0RE_1LE1RB_0LB1RG_0LB0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
