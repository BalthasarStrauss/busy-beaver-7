(* SBC7_13172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_00 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE---_0LA1RF_0RG1RD_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_01 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE1RC_0LA1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_02 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RF_0RE1LG_0LA1RC_0LA---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_03 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA---_1RF0RG_1LG0RC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_04 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA0RC_0LF0RF_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_05 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA0RC_1RD0RF_0RG---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13172_06 : ~halts (TM_from_str "1RB0LA_1LC---_1RF0LD_0RE0RB_0LC0RF_0RG0LA_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13172_07 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_0RE1RA_0LC0RF_0RG1LE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13172_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_1RG0LC_0RC1RF_0RD---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RG0LD_1RA0LA_---0RF_1RC0RG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_10 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RA0LD_1RE0RB_1RB1LF_---0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0RD_1RF0LE_1LA0RD_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13172_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_0LB1RE_1RF0RG_0LF1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_0LD1RE_0RF0RG_0LA0LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13172_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LA0LD_1RE0RB_0RF0RF_1RG1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
