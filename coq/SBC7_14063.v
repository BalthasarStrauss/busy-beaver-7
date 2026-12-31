(* SBC7_14063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14063_00 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD---_1LE1LA_0LF0RA_0LA0LG_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD---_1RE1RA_0RF0LA_0RA0RG_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14063_01 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0LG_1RF0LE_1LC0RD_1LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0RG_1LF0RE_1RC0LD_1RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14063_02 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0LG_1RF0LE_1LC0RD_1LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0RG_1LF0RE_1RC0LD_1RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14063_03 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14063_04 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD1RC_1LD0LE_0LG1RF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD1LC_1RD0RE_0RG1LF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14063_05 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0LF_0LB0LA_0RC0LG_0LA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0RF_0RB0RA_0LC0RG_0RA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14063_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RA_0RB0LA_1LA1RD_1RC1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14063_07 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LB0LA_0RC0LG_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD1RF_0RB0RA_0LC0RG_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14063_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_1RD0LA_1RC0RC_---0RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14063_09 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LG_0LG1RE_0LC1LB_---1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD1RG_0RG1LE_0RC1RB_---1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14063_10 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LG_0LG1RE_0LC1LB_---1RE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD1RG_0RG1LE_0RC1RB_---1LE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14063_11 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD---_1LA1RF_0LA1RD_0RC0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14063_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD---_1LA1RF_0LA1RD_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14063_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD---_1LA1RF_0LA1RD_0RD0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14063_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_1LA0RC_1LD1RD_0RG0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.
