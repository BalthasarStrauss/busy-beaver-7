(* SBC7_13124.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13124) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13124_00 : ~halts (TM_from_str "1RB---_0LC0LG_0LF0RD_1RE0LC_1LF1RG_1RG1LA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF0LD_1LE0RC_1RF1LG_1LG1RA_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13124_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1LB1LB_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1RB1RB_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13124_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1RE_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1LE_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13124_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0LD_0LE0RC_0RC1LA_1LE1RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF0RD_0RE0LC_0LC1RA_1RE1LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13124_04 : ~halts (TM_from_str "1RB---_0LC0RB_1LB0RD_1RE1LF_1LC1RB_0LG0LA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1RB0LD_1LE1RF_1RC1LB_0RG0RA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_13124_05 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1LB0LC_1RF1LG_1RA0RC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_1RB0RC_1LF1RG_1LA0LC_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13124_06 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LE0LG_0RF0LB_1LB1RE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RE0RG_0LF0RB_1RB1LE_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13124_07 : ~halts (TM_from_str "1RB---_0LC0RD_0LB1LD_1RE0LG_1LF1RC_0RD0LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RB1RD_1LE0RG_1RF1LC_0LD0RA_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13124_08 : ~halts (TM_from_str "1RB---_0LC0RD_0LB1LD_1RE0LG_1LF1RC_1RC0LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RB1RD_1LE0RG_1RF1LC_1LC0RA_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13124_09 : ~halts (TM_from_str "1RB---_0LC0RD_0LD1LC_1RD1RE_0RF0RB_1RG0LA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13124_10 : ~halts (TM_from_str "1RB---_0LC0RD_0RA1LD_1RE0LF_1LD1RF_1RB0LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13124_11 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0LE0RA_0RF0LC_0RG0LD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RF1RA_0RE0LA_0LF0RC_0LG0RD_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13124_12 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0LE0RF_0RF0LC_0RG0LD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RF1RA_0RE0LF_0LF0RC_0LG0RD_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13124_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LC_0RE0LG_1RF1RA_1LD1LD_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13124_14 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1RA_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
