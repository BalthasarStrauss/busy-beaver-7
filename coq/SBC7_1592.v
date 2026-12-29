(* SBC7_1592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1592_00 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0LE1LD_1RC1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_01 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_02 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RE_1RF1LE_0RA1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_03 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RF_1RD1LE_1RD1LG_1RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_04 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RG_0RD1LF_1RD1LF_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1592_05 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA1LD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1592_06 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA1LD_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_07 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA1RF_1RD1LE_0LG0RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_08 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA1RF_1RD1LE_0LG0RD_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_09 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA1RF_1RD1LE_0LG0RD_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1592_10 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_1RC0RA_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1592_11 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1RD_0LE1LD_1RC1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1592_12 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1RD_0RA1LD_1RG0RF_0LC1RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1592_13 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1RD_0RA1LD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1592_14 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1RD_0RA1LD_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
