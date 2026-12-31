(* SBC7_18109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_18109_00 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LC_1RE0LG_0LF1RA_0LC0LC_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_01 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1RA_0LE0LB_0RA0LF_1LG1RF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_02 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1RA_0LE0LB_0RA0LF_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LB_0LE0RF_1RG0RF_1LC1RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_0LE0RF_1RG0RF_1LC1RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_0LE1RD_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18109_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LE_1RE1LB_1LD0RF_1RG0LC_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18109_07 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18109_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_1RE1LF_0RG1LF_0LD0LE_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18109_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LD_1LE0RA_0RF0LD_0RC1RG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_10 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0RE1RA_1RF0RF_1LC1RB_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_11 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0RE1RA_1RF0RF_1LC1RB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18109_12 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RE_1LE1RG_0LG0LF_1LE1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_13 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE1RD_1RC0LD_1RB0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18109_14 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE1RD_1RC0LD_1RB0RG_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
