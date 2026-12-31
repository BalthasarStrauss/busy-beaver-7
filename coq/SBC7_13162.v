(* SBC7_13162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13162_00 : ~halts (TM_from_str "1RB---_1LC1RG_1LA1RD_1LC0LE_1LD0RF_1LD0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LB_0LA0RE_1RF0LD_0RD0RF_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_0RB1LE_0LC0RF_0RB1LE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13162_03 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_1LB1RA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_04 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LB_0LE0RD_1RF1LG_0RC0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0RB_0RE0LD_1LF1RG_0LC0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13162_05 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LE_1RG1LE_1RG1LF_0LG0LC_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0RE_1LG1RE_1LG1RF_0RG0RC_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13162_06 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_1LF0LE_0LD0RB_1RG0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_1RF0RE_0RD0LB_1LG0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_07 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RE_1RE1LB_1RF1RD_1LE0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_08 : ~halts (TM_from_str "1RB---_1RC0LB_1LC1RD_1LB0RE_1LD1RF_1RA0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13162_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RC_1RG1LE_1LG0LF_0LD1LA_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LC_1LG1RE_1RG0RF_0RD1RA_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_10 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13162_11 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1LE1RF_0LB1RF_0RG0RA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13162_12 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LF_1LF1RA_1LG1RF_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13162_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1RG0LE_1RB0LF_0RD0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13162_14 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
