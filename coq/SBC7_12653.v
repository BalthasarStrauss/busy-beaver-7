(* SBC7_12653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12653_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LD_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12653_01 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LD_1LE0RG_0LF1LB_1RA1RB_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12653_02 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LD_1LE0RG_1LF1LB_1RF1RB_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12653_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE1RG_1RB0LF_0RG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12653_04 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LA_1LE1LB_1LF0LF_1LG1LC_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD0RA_1RE1RB_1RF0RF_1RG1RC_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12653_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12653_06 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1LE_1LA0LG_1LF1LC_0LC1RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD1RE_1RA0RG_1RF1RC_0RC1LD_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12653_07 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LA0RG_1LF1RC_1LD1LC_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12653_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RE0LG_1LB1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_12653_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_1LE1LA_0RF0LD_0LG1LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_1RE1RA_0LF0RD_0RG1RF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_12653_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1RC0LG_1LB1RF_1RD0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [0;1;0] [1] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12653_11 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RC_1LE0RG_1LF0LE_0LB0LA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12653_12 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LD_1LE0RG_1RB0LC_1RE0RG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12653_13 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LD_1LE0RG_1RB0LC_1RE1RC_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12653_14 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE0RG_1RC0LD_1RB0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
