(* SBC7_18512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RB1RG_1LA0LG_1RD0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RB1RG_1LA1LB_1RC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18512_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0LB---_1LA0LB_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18512_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0LE---_1LA0LA_1RG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0LE---_1LA0LA_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18512_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0LE---_1LA0LB_1RG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0LE---_1LA0LB_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_0RE---_1LA0LB_1RG1RB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1LC---_1LA0LB_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18512_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1RA---_1LA0LB_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1RA---_1LA0LB_1RG0RA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18512_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE1LD_1RE---_1LA0LB_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RF1RD_1LA0RG_1LA0LD_1RD---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RF1RD_1LA0RG_1LA0LD_1RD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18512_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RF1RD_1LA0RG_1LA0LD_1RD---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
