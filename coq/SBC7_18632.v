(* SBC7_18632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB1RE_1LA1RC_1RG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB1RE_1LA1RC_1RG---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18632_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_1LC1LG_1RC0RC_1RA1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_1LC1RG_1RC0RC_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RC_1RC0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RC_1RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RC_1RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RC_1RC1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RC_1RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RG_1RC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB1LE_1LA1RG_1RC1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18632_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA1RD_0RB1LA_1LA1RC_1RG---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18632_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE0LD_1RC0LA_0RB1RA_0RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18632_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE0LD_1RC0LA_0RB1RA_0RA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18632_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RE0LD_1RC0LA_0RB1RA_0RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
