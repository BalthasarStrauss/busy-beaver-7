(* SBC7_14556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14556_00 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE1RC_0LF0RD_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14556_01 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14556_02 : ~halts (TM_from_str "1RB0RB_0RC0RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14556_03 : ~halts (TM_from_str "1RB0RB_0RC0RC_1LD1RF_1LE---_0LF0RA_1RB0LG_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14556_04 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD1RE_0LE0LG_1RA0RF_1LG---_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14556_05 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD1RE_0LE0LG_1RA1RF_1LD---_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14556_06 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1RG_1RE0RA_0LC1LF_---0LG_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14556_07 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD1RE_0LE---_1RG0LF_0RC1RD_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14556_08 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD1RE_0LE0RA_1RB1RF_0LG---_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14556_09 : ~halts (TM_from_str "1RB0RB_0RC0RG_0LD0LE_1LE1LD_1RF0LD_---1RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14556_10 : ~halts (TM_from_str "1RB0RB_0RC0RG_0LD0LF_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14556_11 : ~halts (TM_from_str "1RB0RB_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14556_12 : ~halts (TM_from_str "1RB0RB_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14556_13 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14556_14 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RE_0LE0RA_1RB0LF_0RC1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
