(* SBC7_15151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15151_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1RA_1RB0RF_0LC0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15151_01 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1RA_1RF1LD_0RC---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15151_02 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1RA_1RF1LD_0RD---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15151_03 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_1LB---_0LF0LG_0LB0RE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LA_1RB---_0RF0RG_0RB0LE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15151_04 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_1LB---_0LF0LG_1RE0LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LA_1RB---_0RF0RG_1LE0RB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15151_05 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_0RB---_0LF0RA_1RB0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15151_06 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_0RB---_0LF0RA_1RB0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15151_07 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_0RB---_0LF1RA_1RB0LB_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_15151_08 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_1LB---_0LF0LA_0RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LF_1RB---_0RF0RA_0LA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15151_09 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0LE_0LE1RA_1LC1RF_1LC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15151_10 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0LE_1LC0RA_1LF1RD_1RF1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15151_11 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD0LE_1LC1RA_1LC1RF_1LC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15151_12 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RF_0LB1LB_0LF0RA_1RB0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15151_13 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RF_0LB1LB_0LF0RA_1RB0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15151_14 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD---_0RE0RF_1LF1RG_0LG1RA_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
