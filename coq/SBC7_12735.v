(* SBC7_12735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LG_0RC1RC_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LG_0RC1RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RA_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RA_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_04 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LB1LE_1RB0RG_1LE1RA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12735_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1LE1RB_1RE1RC_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12735_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RB1LD_1LE0RG_1RB0RC_0RG0RB_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12735_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_0RA1RE_1RF1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12735_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_0RB1RB_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12735_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA1RB_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12735_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RE1LD_1RC0LB_0LE0RA_0RD0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LB_1RF0LF_0RB0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LB_1RF0LF_0RB1RC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12735_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LC_1RF0LF_0RB0LD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12735_14 : ~halts (TM_from_str "1RB---_1LC1RG_0LG0LD_0LE0RF_1RF0LF_0RC1RB_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
