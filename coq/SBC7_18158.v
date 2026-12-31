(* SBC7_18158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RC1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RD1LA_---0RF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RD1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RD1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RF_0RE1LA_1RA1RG_---0RE_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RF_0RE1LA_1RA1RG_---1LE_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_1RE1LA_1RF0RF_1RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RE_1LA1LA_---0RF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18158_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RE_1LA1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18158_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RF_1LA0RB_0RA0LA_1RG---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18158_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RA_1LE0RF_1RG1LA_0LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18158_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RC_1RG1RB_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_18158_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD1RF_1LE1LF_1LB1RD_0RA0LG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_18158_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1RD1RF_1LE1LF_1LB1RE_0RA0LG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18158_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RE_1LA1RD_1RF1RG_0RA0RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
