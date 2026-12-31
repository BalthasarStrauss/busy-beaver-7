(* SBC7_15070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15070_00 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_1RC1LE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15070_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LC1RD_1RA1LB_1RC1LE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15070_02 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD---_1LF0LE_0RD1LD_1LG1RA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15070_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD---_1LF0LE_0RD1LD_1LG1RA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15070_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD1RF_0LA0RE_0LC1LC_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15070_05 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0LG_1LB0RA_---1LF_1LC1RD_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15070_06 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RE_1RC1LF_1LG0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15070_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RC_1LB0RG_0LA0RF_0LD---_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15070_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RG_1LB0RG_0LF0LE_0RD1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15070_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1LB_0LC1LG_1RF0RD_1LE1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15070_10 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1LF_0LE---_1RF1LB_1LG1RA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15070_11 : ~halts (TM_from_str "1RB0RF_1RC0LF_0LD---_1RF1RE_0LB0RA_0RG1LE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15070_12 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15070_13 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15070_14 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
