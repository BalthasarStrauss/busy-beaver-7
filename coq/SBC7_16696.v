(* SBC7_16696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_00 : ~halts (TM_from_str "1RB1RC_0LC1LB_0RE1LD_0RB1RF_0LF0RG_1RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16696_01 : ~halts (TM_from_str "1RB1RC_0LC1LB_0RF1RD_0LE---_1RG1LF_0LE0RG_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_02 : ~halts (TM_from_str "1RB1RC_0LC1LB_0RG1LD_1RE1RF_0RA1LF_---0LC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16696_03 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_04 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF1RD_1LE0RG_0RB0RF_0RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_05 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RG1RD_1LE---_0RB0RF_0RG0LD_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_06 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RD1LB_0LE0RF_1RF0LA_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_07 : ~halts (TM_from_str "1RB1RC_0LC1LC_0RG1LD_1RE1RF_0RA1LF_---0LC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16696_08 : ~halts (TM_from_str "1RB1RC_0LC1LC_1LF0RD_0RE0LC_0LC0RG_1RE1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_09 : ~halts (TM_from_str "1RB1RC_0LC1LD_0RG1LA_---0LE_1RF0LF_0RA0LB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16696_10 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RF0LD_0RE1LB_1LB1RG_0RA0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_11 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RE1LD_1RA0LD_1RF0RA_0RG0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_12 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RE1LD_1RA0LD_1RF0RA_1RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16696_13 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RE1LD_1RA0LD_1RF0RA_1RG0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16696_14 : ~halts (TM_from_str "1RB1RC_0LC1LE_0RE1LD_1RA0LD_1RF0RA_1RG0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.
