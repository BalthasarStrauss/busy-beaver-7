(* SBC7_13105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_1RG---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13105_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_1LE1RF_1RG0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_02 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1LG_0RF0RD_1LA0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13105_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RF_0RD1RF_0RG---_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13105_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0LE_1RD0RF_0RG---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RB_0RF---_1LG1RC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13105_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD---_0LE1RA_1RF0LF_0LD0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_07 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RF_0RE0LF_0LA1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_08 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RF_0RE1LG_0LA1RC_0LE0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_09 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE---_0LA1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_10 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE1LF_0LA1RC_---0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_11 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA0RC_1RD0LF_0RG1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13105_12 : ~halts (TM_from_str "1RB0LA_1LB1RC_0LG0RD_1LE1RF_1LA0RC_0LA0RE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13105_13 : ~halts (TM_from_str "1RB0LA_1LC---_1LE0RD_1RF0LC_1RC1RG_1RC0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13105_14 : ~halts (TM_from_str "1RB0LA_1LC---_1LF1LD_1RE0RA_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
