(* SBC7_19248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19248_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RF_0RB1LC_1RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19248_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RF_0RC1LC_1RA1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RF_1RB1LC_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RF_1RB1LC_1RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_19248_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_19248_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_19248_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_1LC1LE_0RC1RB_1RA1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19248_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LB1RB_1RB1RE_0RC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LB_1LG0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_0LA0RF_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19248_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LD_1RF0RF_1RA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC1LD_1LD0RA_0RE1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC1LE_0RC0RF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19248_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC1LE_0RC0RF_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
