(* SBC7_15067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15067_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0RE1LE_1LF0LD_1LG1RA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15067_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0RE1LE_1LF0LD_1LG1RA_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0LA_0LE1LD_1RE1RA_1RA0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15067_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0LA_1RE1LD_---1RF_1RA0LG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0LG_0LE1LD_1RE1RA_1RA0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15067_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RA_0RC1LE_1LF---_0LD0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_0LE1LD_1RE1RA_1RA1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15067_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_1LB0LD_1RF1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15067_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_1RF1RE_0LC1LG_1LD1RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RF_0LE1LD_1RE1RA_1RA1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15067_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RG_0LC1LE_1RF1LE_1RD1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_15067_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LE_1RF1LC_1RE0LD_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LF_0LE1LD_1RE1RA_1LB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LG_0LE1LD_1RE1RA_1LG0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15067_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1LG_0LE1LD_1RE1RA_1RA0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
