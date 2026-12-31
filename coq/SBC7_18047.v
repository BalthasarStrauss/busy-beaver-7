(* SBC7_18047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_18047_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LF1LD_0LE0RB_1LB0RD_1RD0RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18047_01 : ~halts (TM_from_str "1RB---_0LC1RF_1RA0LD_0LE1LD_0RB1RF_1RC0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18047_02 : ~halts (TM_from_str "1RB---_0LC1RF_1RA0LD_0RE1LB_1RC1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18047_03 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RC_1LB0RA_0RG0RE_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18047_04 : ~halts (TM_from_str "1RB---_0LC1RF_1RB0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18047_05 : ~halts (TM_from_str "1RB---_0LC1RG_0RF1RD_1LE0RF_1RG1LC_0RG0LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18047_06 : ~halts (TM_from_str "1RB---_0LC1RG_1LB0LD_1RE0LA_0RF1LF_0RB0RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18047_07 : ~halts (TM_from_str "1RB---_0LC1RG_1LB0LD_1RE0LA_0RF1RF_0RB0RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18047_08 : ~halts (TM_from_str "1RB---_0LC1RG_1LE0RD_0RB1RA_1RF0LE_0RB1RC_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18047_09 : ~halts (TM_from_str "1RB---_0LC1RG_1LF0RD_0RE1LG_1RC1RA_1LD0LF_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18047_10 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1LC1RD_0RA1RF_1RG0RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18047_11 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RF_1LE1RA_1RC0LD_1RG0LC_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18047_12 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RF_1LE1RA_1RC0LD_1RG0LC_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18047_13 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RF_1LE1RA_1RC0LD_1RG0LC_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18047_14 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0RF_1LE1RA_1RC0LD_1RG1LE_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
