(* SBC7_19122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LB_1RA0LG_0RG---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LB_1RA0LG_0RG---_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LB_1RA1RA_0RG---_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LB_1RA1RC_0RG---_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LB_1RA1RC_0RG---_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LB_1RA1RG_0RB1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LD_1RA0LG_0RG---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LD_1RA0RG_0RB---_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LD_1RA1RC_0RG---_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LG_1RA0LB_0RB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LG_1RA0LD_0RB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19122_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC0LG_1RA0LG_0RB1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19122_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC1LD_1RA1RB_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC1LD_1RA1RD_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19122_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LC1LG_1RA0LB_0RB---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
