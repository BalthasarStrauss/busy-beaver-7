(* SBC7_14363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14363_00 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RE_1LB---_0LF0LA_0RF1LA_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LE_1RB---_0RF0RA_0LF1RA_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14363_01 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RE_1LB---_0LF0LA_0RF1LA_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LE_1RB---_0RF0RA_0LF1RA_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14363_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1RG_0RE0RB_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_14363_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD1RE_0RE---_1LB1RA_0LA0RF_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14363_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_05 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LB0RD_0RE0RE_1RC0LC_1LA1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_06 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RC_1RE0LA_---0RF_1LG1LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LC_1LE0RA_---0LF_1RG1RB_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14363_07 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_1LE---_1LA0RB_0LE1RF_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_1RE---_1RA0LB_0RE1LF_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_08 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1LA_0LE0RA_0RF1LC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1RA_0RE0LA_0LF1RC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1LA_0LE0RA_1LB1LC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1RA_0RE0LA_1RB1RC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_10 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1LA_0LE0RA_1RB1LC_---1RG_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1RA_0RE0LA_1LB1RC_---1LG_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1LA_0LE1RA_0RF1LC_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1RA_0RE1LA_0LF1RC_0RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_12 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1LA_0LE1RA_1LB1LC_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD1RA_0RE1LA_1RB1RC_0RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14363_13 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RE_0LE0RG_1RB0LB_0RA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14363_14 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD---_1LE0LA_1LF0LD_0LG0RF_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD---_1RE0RA_1RF0RD_0RG0LF_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.
