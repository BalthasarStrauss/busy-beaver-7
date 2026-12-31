(* SBC7_18341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_00 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LE_1RE1LG_0LF0RG_---1RC_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18341_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LG_1RE1LF_1LA0RF_1RD0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE---_1LA0RF_1RG0RB_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_03 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE0LC_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_04 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE0LF_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_05 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE0RB_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_06 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE1LG_1LA0RF_1RD0RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_07 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE1LG_1LA0RF_1RD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_08 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RB_1RE1RB_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18341_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18341_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE---_0RF1LG_1LB1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18341_11 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE---_0RF1LG_1LG1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18341_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE0RG_0RF1LB_1LB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18341_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE0RG_0RF1LB_1LB1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18341_14 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE0RG_0RF1LB_1LG1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.
