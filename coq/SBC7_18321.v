(* SBC7_18321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_18321_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RG1LD_1RE0LB_---0RF_0RA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [1;1;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18321_01 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD0RF_0LE1LD_1RA---_0RA0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18321_02 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD1RE_1LA1LD_---0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_18321_03 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD0RE_1LA1LD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18321_04 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1LC_1RE1LC_1RG0RF_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18321_05 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1LC_1RE1RC_1RG0RF_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18321_06 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RE_1LA1LD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18321_07 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RF_---1RE_1LA1LE_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18321_08 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RF_0LE1LD_0RB---_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18321_09 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18321_10 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD0RF_1RE1LD_1RG1RC_---0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18321_11 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RE_1LA1LD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18321_12 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RE_1RB1LD_---1RF_0RA0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C E [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18321_13 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RF_---1LE_1LA1LE_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18321_14 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RF_0LE1LD_0RB---_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
