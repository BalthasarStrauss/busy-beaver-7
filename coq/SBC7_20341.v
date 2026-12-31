(* SBC7_20341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20341_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_1RG1LE_1RA0LD_0RF0RE_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_20341_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RD_1RA0LE_0LB1RG_0RG0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20341_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB1LE_1RE0LD_1RC0RA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20341_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB1RE_1RC1LE_1RA0LD_0RG0RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20341_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB1RG_1RC1LE_1RA0LD_0RF0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20341_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD1LA_1LE0RE_0LB0LF_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD1RA_1RE0LE_0RB0RF_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20341_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD1LG_1LE0RF_0LA0LC_0LB1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD1RG_1RE0LF_0RA0RC_0RB1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20341_07 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD---_1LE1RF_0LB0LC_0RG0LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20341_08 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20341_09 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD---_0LF0RE_0RG0LC_1RG1LD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20341_10 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0RA_1LE0LD_1RE0RB_0LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20341_11 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0RG_0LF0RE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_20341_12 : ~halts (TM_from_str "1RB1RF_1RC1LG_0LD---_1RA1LE_1LA0RA_0RG0LF_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20341_13 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1LA_---1RE_0LB1LC_1LE0RA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD1RA_---1LE_0RB1RC_1RE0LA_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_20341_14 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD---_0RE0LE_1RF0RB_0LB0LA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.
