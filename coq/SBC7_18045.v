(* SBC7_18045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18045_00 : ~halts (TM_from_str "1RB---_0LC0RG_0LF1RD_0RE0RA_1RC0RG_1LG1RF_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18045_01 : ~halts (TM_from_str "1RB---_0LC0RG_0RF1LD_0LE0RB_1LF1RE_1RB0LA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18045_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RB0RA_1RB1LF_1RG1LD_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18045_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1LE0LB_1RF0LD_0LC0RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18045_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1LE0LB_1RF0LD_0LC0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18045_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1LE0LF_1RF0LD_0LC0RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18045_06 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RG1LD_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18045_07 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_18045_08 : ~halts (TM_from_str "1RB---_0LC1LB_0RE0LD_1RA1LB_1RF0LG_0RG1RE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18045_09 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE0LF_0LA1RF_0RG0RA_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18045_10 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_0LA1RF_0RG0RA_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18045_11 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18045_12 : ~halts (TM_from_str "1RB---_0LC1LE_1RD0LB_1RA0RE_1RG1RF_0RA0RD_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18045_13 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1RD_1RE1RB_1LD1RG_1RD0LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18045_14 : ~halts (TM_from_str "1RB---_0LC1LG_1LB0LD_1RE0LA_0RF1RG_0RB0RE_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
