(* SBC7_17984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17984_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LB_1RE0RB_1RG1RF_1RE0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17984_01 : ~halts (TM_from_str "1RB---_0LC0LC_1RE1LD_1LB1RB_1RF0RE_1LB0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_17984_02 : ~halts (TM_from_str "1RB---_0LC0RA_1LD0RD_1RE0LF_1RF1RB_0LG0RE_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17984_03 : ~halts (TM_from_str "1RB---_0LC0RD_0RD1LC_1RE0LE_1LF1RG_0LG1LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_17984_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LG0LD_0RE0RA_1RF1RC_0RB0RA_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17984_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RC0LE_1RF0LC_1RG1RA_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17984_06 : ~halts (TM_from_str "1RB---_0LC0RF_1LF1RD_0RE0RA_1RC0RF_0LD0LG_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17984_07 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE1LB_1LB1RC_0RG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17984_08 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0RD_0LE0LC_1LC1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17984_09 : ~halts (TM_from_str "1RB---_0LC0RG_0RD0LC_1RE1RC_1LF0RA_1RF0LG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17984_10 : ~halts (TM_from_str "1RB---_0LC0RG_0RF0LD_0RE1LB_1LB1RC_1LA1LE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17984_11 : ~halts (TM_from_str "1RB---_0LC0RG_0RG0LD_1LE1RF_0LF1LC_0RB0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17984_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RD_1LB1RF_0RB1RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17984_13 : ~halts (TM_from_str "1RB---_0LC1LB_1RC1RD_1RE0RF_0LE0LB_1RG0RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17984_14 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE0LF_0LG1RF_0RG0RA_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
