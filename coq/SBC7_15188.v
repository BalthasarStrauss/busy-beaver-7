(* SBC7_15188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_1RD1LE_1RE1LB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_1RE0LD_1LB---_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15188_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB1RD_0LB1LE_0RD0LE_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB1RD_1LE0LC_1LC0LE_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RF_1LC0RD_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RF_1LC0RD_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_1LE0RF_0LA0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_1LE0RF_0RB0RF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_1LE0RF_0RE0RF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_1LE0RF_1LC0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1111 d1=1110 d1a=111 *)
Lemma sbc7_15188_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0LB1LF_1RF1RC_0RA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [0;0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15188_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15188_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RE0LB_0LB0RF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15188_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
