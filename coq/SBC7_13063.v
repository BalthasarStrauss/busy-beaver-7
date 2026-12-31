(* SBC7_13063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13063_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RE1LD_1LB0RF_0RD1LG_0LG1RE_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LE1RD_1RB0LF_0LD1RG_0RG1LE_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13063_01 : ~halts (TM_from_str "1RB---_0LC0LF_0LE0RD_0RB0LB_1RF1LG_0RG0RA_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RE0LD_0LB0RB_1LF1RG_0LG0LA_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_02 : ~halts (TM_from_str "1RB---_0LC0LF_1LD0RD_0LE0LG_1RF1LC_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RD0LD_0RE0RG_1LF1RC_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_03 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_1LB1LA_0RD0LG_0RC0RG_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_1RB1RA_0LD0RG_0LC0LG_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13063_04 : ~halts (TM_from_str "1RB---_0LC0LG_0LF0RD_1RE0LC_1LF1RG_1RB1LA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF0LD_1LE0RC_1RF1LG_1LB1RA_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_05 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1RC_1LE1LA_0LF0RB_1LC1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LD1LC_1RE1RA_0RF0LB_1RC1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_13063_06 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0LD_1LB1RA_0RF0RD_1RB1RE_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13063_07 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1RE1LB_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1LE1RB_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13063_08 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1RE1LB_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1LE1RB_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE0RB_0RF1LA_1LB0RB_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE0LB_0LF1RA_1RB0LB_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13063_10 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_11 : ~halts (TM_from_str "1RB---_0LC0RB_0LG0RD_1RE1LF_0RF0LB_1LG0RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0RG0LD_1LE1RF_0LF0RB_1RG0LG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_12 : ~halts (TM_from_str "1RB---_0LC0RB_1RE0LD_1RE1LG_1RF0LA_1LC1LB_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE0RD_1LE1RG_1LF0RA_1RC1RB_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_13 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE0LG_1RF0LB_1LG1LB_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE0RG_1LF0RB_1RG1RB_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13063_14 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LE0LG_0RF0LB_1LB1LC_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RE0RG_0LF0RB_1RB1RC_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
