(* SBC7_17330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_00 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LB1RF_0LB0RC_0RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_01 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LB1RF_0LB0RC_0RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17330_02 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1LF_0LB0RF_0RA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17330_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1RF_0LB0LF_0RA0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_04 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RA0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_06 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17330_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LF_1LE1RB_0LB0RC_0RB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17330_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1RE_1LE1LF_0LB0RF_0RA---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RA0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_12 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17330_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17330_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_0LF0LE_0RF1LD_1RA1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
