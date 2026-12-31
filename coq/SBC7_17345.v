(* SBC7_17345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17345_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RA_1RE1LF_0LD---_0LA1LA_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17345_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RA_1RE1LF_0LD---_0LA1LA_1RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LC0LD_1RE1RC_0LF0RA_0RE1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17345_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LE1LE_1LB0LE_0RC1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17345_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17345_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17345_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17345_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17345_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17345_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
