(* SBC7_14969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14969_00 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RD1RC_1LE1RA_0LA0RG_0LG---_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14969_01 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RD1RC_1LE1RA_0LA1RF_0LD0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14969_02 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RE1RD_0RE0LC_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14969_03 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RE1RD_0RE0LC_1LF1RA_0LG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14969_04 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_0RE0RG_1LA0RF_0RC0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14969_05 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_0RE1RG_1LA0RF_0RC0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14969_06 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_0RE1RG_1LA0RF_0RC0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_07 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0LA_1RA0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_08 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0RC_1RA0LB_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_09 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0RC_1RA0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_10 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0RD_1RA0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14969_11 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0RG_1RA0LB_0RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_12 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0RG_1RA0LB_0RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_13 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE0RG_1RA0LB_0RA0LD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14969_14 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LE1RD_1LE1LB_1RA0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
