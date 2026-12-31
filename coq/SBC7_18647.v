(* SBC7_18647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18647_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0LD_1RF1LA_1LF0LG_1RC0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RA_0RE1RE_1LF0LC_1RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18647_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RA_0RE1RE_1LF0LE_1RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RA_1RF1LC_1LC1RD_0RE1LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18647_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RE_1LA1RD_1RB1LF_0RF0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18647_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RE_0LA1LA_0RD0RF_1LD---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;0] [0] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18647_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0LF_1RE0RA_1LC1RA_1LD1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18647_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_1RE1RG_1LA0RF_0LD---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18647_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RB_1RE1RG_1LA1RF_1LA---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LA_1LB1RE_1RF0LF_0RD1LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18647_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1RE1LA_0RF0LB_1RA1RD_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RA0LC_1LD1RF_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RA0LC_1LD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RC0LC_1LD1RF_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18647_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RC0LC_1LD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
