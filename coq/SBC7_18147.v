(* SBC7_18147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_18147_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RB_1LE1RE_1LA0RA_0LE0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18147_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_0LE1RG_1RC0RD_1LC---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18147_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_0LE1RG_1RC0RD_1RG---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18147_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD1LF_0RE0RF_1LF1RB_0LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18147_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RF0LE_1LD1RC_0RC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18147_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RE_1RD0LE_0RG1RF_0RA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18147_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RG_0LA1LE_0RF0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18147_07 : ~halts (TM_from_str "1RB0LD_0LC---_1RE0LD_1LC0LD_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18147_08 : ~halts (TM_from_str "1RB0LD_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18147_09 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RF0RD_0RE1RG_0LF0RC_1LA1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18147_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RB0RD_1LA1LD_1RF1RA_1RG0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18147_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RF_1RC0LG_0LE---_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18147_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RG_1RF0LG_1RC1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18147_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RC_1RC0LF_1LG0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18147_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LF_0LG---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
