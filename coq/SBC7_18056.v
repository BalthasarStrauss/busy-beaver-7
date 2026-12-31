(* SBC7_18056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18056_00 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1RE_0LF1RA_1LG0RD_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18056_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LC0LF_1RB1RA_1LC1RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18056_02 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE1LC_1RF0LG_1RB0RA_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18056_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RD_0RF1LC_1RD0LG_0LB1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18056_04 : ~halts (TM_from_str "1RB---_1LC1RD_0LE0RD_0RF1LC_1RF0LG_0LB1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18056_05 : ~halts (TM_from_str "1RB---_1LC1RD_0LF0RD_1LB0RE_1LB1RG_1LA0LD_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [1] [1;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18056_06 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1RD_1RF1LE_0RC1LF_0RG0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18056_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18056_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18056_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0RE1LE_0LC0RA_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18056_10 : ~halts (TM_from_str "1RB---_1LC1RE_0RG1RD_1LF1LE_0RG0LD_1RG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18056_11 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0RA1RA_1LC0RF_0LD1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18056_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB0RD_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18056_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD0LG_0RC1RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_18056_14 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LB_0LE1RD_0RA0RD_1LG0RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.
