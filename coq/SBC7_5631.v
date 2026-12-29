(* SBC7_5631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5631_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LG_1RA0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5631_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LG_1RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LG_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LG_1RD1RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RD_0RB0LD_1LA0LE_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RD_0RB0LD_1LA0LE_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RD_0RB0LD_1LA0LG_1RA1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RD_0RB0LD_1LA0LG_1RA1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RD_0RB0LD_1LA0LG_1RA1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RD_0RB0LD_1LA0RG_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5631_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG0LD_0RE0LB_0RF1RF_1RA0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5631_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG0LD_0RE0LB_1LD1RF_1RA1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5631_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG0LD_0RE0LB_1RF0LD_1RA1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5631_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG0LD_0RE0LB_1RF1RB_1RA1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5631_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1RA_0RE---_0RF1LB_0LC1RA_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
