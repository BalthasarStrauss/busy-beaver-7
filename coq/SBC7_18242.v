(* SBC7_18242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18242_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE1RD_1LE1RF_1RD0LF_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18242_01 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RD1LB_0RE1LG_1LB1RC_0RD0LE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18242_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RD1LB_0RE1RG_1LB1RC_0RD0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18242_03 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1RE1LA_1LA1RC_0RG---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_04 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE---_1LF1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_05 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE---_1LF1RA_0LA0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_06 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE0LG_1LF1RA_0LA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_07 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE0RG_1LF1RA_0LA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_08 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE0RG_1LF1RA_0LA0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_09 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE0RG_1LF1RA_0LA1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_10 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE1RG_1LF1RA_0LA0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18242_11 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE1RG_1LF1RA_0LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_12 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RG1RD_0RE---_1LF1RA_0LA0RG_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_13 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RG1RD_0RE0RG_1LF1RA_0LA0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18242_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE---_1LF1RA_0LG0RC_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
