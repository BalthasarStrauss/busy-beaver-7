(* SBC7_6419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6419_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RE1LD_1RF1LB_1LD1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF0LE_0RB1RC_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF0LE_0RD1RC_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF0LE_0RE1RC_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF0LE_1RC1RC_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF0LE_1RD1RC_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_0LD0LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_0LD0RD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_6419_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_0RB1LG_1RA0RB_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_0RF0LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6419_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_1LD1LG_1RA0RB_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6419_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_1LD1LG_1RA0RB_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_1LF0LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6419_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_1RF1LE_1RD0LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6419_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0LE1LE_1LB0RC_1LB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.
