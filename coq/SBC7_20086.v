(* SBC7_20086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20086_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1LD_0RA---_1RF0LE_0LG0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20086_01 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1RD_0LA---_1RF0LE_0LG0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20086_02 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LE1RD_1LE---_1RF0LE_0LG0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=100101 d1a=1 *)
Lemma sbc7_20086_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LG1LD_0LE0LB_0RA1RE_1RG---_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20086_04 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RD0LD_0RE1LB_1LB1LF_0RA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20086_05 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RD0LD_0RE1LB_1LF1LG_0LC0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20086_06 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RE1RD_0LE---_0RG1LF_0LB0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20086_07 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RG0LD_1RE1RB_1LF---_1RE0RG_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20086_08 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LF1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20086_09 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LF1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20086_10 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LC1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20086_11 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LC1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20086_12 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1RD_0RE1LE_1RF0LC_1LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20086_13 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RD0LD_0RE1LB_1LB1LF_0RA---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20086_14 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RD0LD_0RE1LB_1LB1LF_0RA---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
