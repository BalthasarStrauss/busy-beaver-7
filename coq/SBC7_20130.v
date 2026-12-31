(* SBC7_20130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20130_00 : ~halts (TM_from_str "1RB1RC_1RC1RD_0RD0LF_1RE0RG_1LC1RC_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20130_01 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LA0RD_1RE---_1LF0RF_0RC0LG_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20130_02 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LC0LD_1LA1LD_1RC1RF_0RB0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20130_03 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0LE_0LA0LC_0RF0RG_1LG---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20130_04 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0LE_0LA0LC_0RF0RG_1RC---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20130_05 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0LE_0LA0LC_0RF0RG_1RC---_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20130_06 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD1LE_0LA0LC_0RF0RG_---1LG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20130_07 : ~halts (TM_from_str "1RB1RC_1RC1RG_0RD0LF_1RE0RG_1LC1RC_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20130_08 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LE_0LA0LC_1LB0RF_1LE0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20130_09 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RE_1RF0LC_0LA0RB_---0RE_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20130_10 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RE_1RF0LC_0LA0RB_---1RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20130_11 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0LF_0RE0RG_1RA0RC_1LC1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20130_12 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA0LF_1RE1RG_0RC0RD_1LC1LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20130_13 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA0LF_1RE1RG_0RC0RD_1LC1RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20130_14 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LA1RF_0LC1LE_1RA0LD_1RG---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.
