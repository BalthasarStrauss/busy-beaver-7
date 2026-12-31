(* SBC7_18115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE0LF_0LB0RA_0RC0RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RF_0LB0RA_0RC0RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18115_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_0LF1RA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18115_03 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1RE1RF_0LF0RA_1LG0RE_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_04 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LC_0RE0RF_0LB1RA_1RG0RG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18115_05 : ~halts (TM_from_str "1RB---_1LC1LE_0RB1RD_0RF1RC_1LF1RF_1RG0LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_06 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0LE1RA_0RG1RF_0RD0RG_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_07 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0LE1RA_1LC1RF_0RD0RG_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_08 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1LG_0LB1RA_---0RG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_09 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1LG_0LB1RA_0RF0RD_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_10 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1LG_0LF1RA_1LC0RG_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_11 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1LG_0LF1RA_1LC0RG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18115_12 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LC0LF_1RB1RA_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18115_13 : ~halts (TM_from_str "1RB---_1LC1LG_1RF0LD_1RE0LD_0RF1RF_0LG1RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18115_14 : ~halts (TM_from_str "1RB---_1LC1RA_1RF0LD_0RE0LF_1RB1RG_0LG0LB_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
