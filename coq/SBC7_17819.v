(* SBC7_17819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17819_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA---_1RF1LD_0RB0RG_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA---_1LF1RD_0LB0LG_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17819_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LG_1RB0RF_1RC1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0RG_1LB0LF_1LC1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17819_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1LG_0RB0LD_1RB1LF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---1RD_1RE1RG_0LB0RD_1LB1RF_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17819_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE0LD_1LC---_0LF0LA_1RE0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE0RD_1RC---_0RF0RA_1LE0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17819_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LE---_1LF0RF_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RE---_1RF0LF_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17819_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_0RE0RG_1LF0RA_1LA---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_0LE0LG_1RF0LA_1RA---_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D B [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17819_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_1LE---_1LF0LD_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_1RE---_1RF0RD_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17819_07 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0RE1LG_1RA0LF_0LD1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_0LE1RG_1LA0RF_0RD1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=001100 d1a=001 *)
Lemma sbc7_17819_08 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0LE_1LA0LD_1RF0LG_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0RE_1RA0RD_1LF0RG_1LG---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D B [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [0;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17819_09 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0LE_1LA0RB_1RF0LG_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0RE_1RA0LB_1LF0RG_1LG---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D A [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17819_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1LE1LG_1RF1RG_0RC0RE_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RE_1RE1RG_1LF1LG_0LC0LE_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17819_11 : ~halts (TM_from_str "1RB0LC_0LA0LE_0LD1RF_1RE1LB_1LF---_0RG1RC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_0RD1LF_1LE1RB_1RF---_0LG1LC_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17819_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1RE_0RC---_1LF1LG_1LA0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1LE_0LC---_1RF1RG_1RA0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17819_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0RG_1LE1RA_1LF0LE_1LC0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1LD0LG_1RE1LA_1RF0RE_1RC0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17819_14 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_0RG0RF_0LE---_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_0LG0LF_0RE---_1LD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
