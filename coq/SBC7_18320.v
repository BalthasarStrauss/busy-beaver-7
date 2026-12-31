(* SBC7_18320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18320_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LD1LC_1RE0RG_1RF---_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18320_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LA0RE_1RF1LC_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18320_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1LD_1RE0LB_---0RF_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18320_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1LD_1RE1LF_---0RF_0RA0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18320_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_1LG0RE_1RF0LD_0RD0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18320_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD1LC_1RD1RE_1RG1RF_---0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18320_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD1LC_1RE0RG_---1RF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD1LC_1RE1LC_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD1LC_1RE1RB_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LD1LC_1RE1RC_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001101 d1=001111 d1a=- *)
Lemma sbc7_18320_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LD_1RE1RF_0RA0RD_1RG1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RE1LD_1LC0LE_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RE1LD_1LC1LD_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RE1LD_1LC1RB_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18320_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RE1RD_1LC1LD_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.
