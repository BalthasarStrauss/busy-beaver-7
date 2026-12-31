(* SBC7_17252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17252_00 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LE0RD_1LB0RF_1RF0LC_1LC0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17252_01 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RE0LD_1LC1RD_1RF0RB_0RA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17252_02 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LB0LD_1RE0LA_0RF0RC_0RB0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17252_03 : ~halts (TM_from_str "1RB1RG_0LC1RG_1RA1LD_1RD0LE_1LB0RF_1RA---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17252_04 : ~halts (TM_from_str "1RB1RG_0LC1RG_1RB1LD_1RD0LE_1LB0RF_1RA---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17252_05 : ~halts (TM_from_str "1RB1RG_0LC1RG_1RC1RD_0RE---_1LF0RA_0LG0RE_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17252_06 : ~halts (TM_from_str "1RB1RG_0LC1RG_1RF1LD_0LE0LE_1LB0RF_1RA---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17252_07 : ~halts (TM_from_str "1RB1RG_0RC---_0LC0RD_1RE0LF_1LF1RA_1RD1LG_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17252_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17252_09 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF0LF_1RA0RD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17252_10 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF1LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17252_11 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF1LB_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17252_12 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_1LE0LF_1RF1LC_0RA0RF_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17252_13 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_0LD1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17252_14 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_0LD1LE_1LF0LF_1RA0RD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
