(* SBC7_14033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0LB0LB_0RA1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0LB0LB_0RA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0LB0LB_0RA1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0LB0LB_0RA1RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0LG0LB_0RA1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RA0LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RA0LB_0RA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RA0LB_0RA1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RA0LB_0RA1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RA0LB_0RA1RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RG0LB_0RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14033_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_0RG0LB_0RA1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14033_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0LC_1LA0RG_0RD0LC_0LC1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14033_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0RC_0RE0LG_1LA0LG_1RE---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14033_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD0RC_0RE0RG_1LA0LG_1RE---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
