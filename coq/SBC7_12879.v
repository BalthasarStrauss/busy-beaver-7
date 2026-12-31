(* SBC7_12879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_00 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_0RE0RF_1LD1LF_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_01 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_0RE0RF_1LF0LD_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_02 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_1RE0RF_0RC1LF_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12879_03 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0LG_0RF---_1RA0LE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12879_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0LG_0RF---_1RA1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RB_0LF0RE_0RD1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_06 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_0RD0LA_0RC---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_1LE1RD_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12879_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LB_0RF---_1LG1RA_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12879_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LB_0RF---_1RA0LE_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1RF_0RD1RB_0LF0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12879_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_1RE1LA_---0RF_1LC0LG_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G C [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12879_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RF_1LE0RB_0RF1RF_0RD0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12879_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD0LE_0LC---_1LF1RE_1RG0LE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12879_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD1RD_0LE---_1RG0LF_1LE1RF_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
