(* SBC7_17999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17999_00 : ~halts (TM_from_str "1RB0LA_1LC---_0LB1LD_1RE0RA_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17999_01 : ~halts (TM_from_str "1RB0LA_1LC---_0RD1LD_1RE0LG_0RA1RF_0RC0LC_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17999_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0RG---_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_17999_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_0LE0RG_1LB1LA_0RD---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [1] [0] [0;1;1] [0] [0;0;1;0;0;0] [1;0;1;0;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17999_04 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0RD_0RF1LE_1RF1RA_1LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17999_05 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD1RG_1LE0RB_1LA0LF_---0LG_1LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17999_06 : ~halts (TM_from_str "1RB0LA_1RC0RE_0LD1LB_1RC1LA_1RD1RF_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17999_07 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RF_1RD0LE_0RC1LB_1RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17999_08 : ~halts (TM_from_str "1RB0LB_0LC---_1RB1LD_1RE1RF_1RG0RF_0RE0LF_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17999_09 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LG1LA_1RA0RE_1RF0RA_0RD1LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17999_10 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE0RB_1RF0RG_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17999_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LE0LD_1RA0RE_1RF0LG_1LA1RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17999_12 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE0RA_1RF0RG_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17999_13 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE0RG_1RF0RE_1LA0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17999_14 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE0RG_1RF0RE_1LA0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
