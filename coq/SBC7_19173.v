(* SBC7_19173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RD_1LE0LD_1RF1LD_---0RB_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19173_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1LC_0RE0RA_1LF1LC_0LE0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_02 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_03 : ~halts (TM_from_str "1RB0RG_0LB0LC_0RD1LE_1LE1RF_0LF0RA_1RC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_04 : ~halts (TM_from_str "1RB0RG_0LB0RC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_05 : ~halts (TM_from_str "1RB0RG_0LB1LC_0LD---_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_06 : ~halts (TM_from_str "1RB0RG_0LB1LC_0LD0RA_1RE0LE_0RF1RB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19173_07 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD1LE_1LE1RF_0LF1RA_1RB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19173_08 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD1LE_1LE1RF_0LF1RA_1RB0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19173_09 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD1LE_1LE1RF_0LF1RA_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19173_10 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1LD0LE_0LF1LE_1RA1RB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19173_11 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19173_12 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19173_13 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0LF_1LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19173_14 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0LB_1LE1RF_0LF0RA_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
