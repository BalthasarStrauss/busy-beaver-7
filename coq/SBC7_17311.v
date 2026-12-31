(* SBC7_17311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LC0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LE0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17311_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0RB0LB_1RA0RB_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17311_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0RB0LG_1RA0RB_1RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0RC0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0RD0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0RE0LB_1RE0RB_1RA0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0RE0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1LB0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1LC0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1LC0LD_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1LC0LD_1RE0RB_1RA1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17311_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RC0LB_1RA0RB_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17311_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RC0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17311_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RC0LG_1RA0RB_1RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
