(* SBC7_17639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17639_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17639_01 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0RB_1LE1RB_0LF0LE_0LB0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0LD0LB_1RE1LB_0RF0RE_0RB0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17639_02 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RA_1LE1RD_1LG1LF_0LC0LE_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LA_1RE1LD_1RG1RF_0RC0RE_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17639_03 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LC_1LA1RB_1LC0LF_1RC0LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RC_1RA1LB_1RC0RF_1LC0RG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C E [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17639_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_0LA0LF_0LG0RA_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_0RA0RF_0RG0LA_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17639_05 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RG_1LB1RD_0RG0LF_0LG1LE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LG_1RB1LD_0LG0RF_0RG1RE_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17639_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RE_1LB1RD_1LD0RA_0RE0LG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LE_1RB1LD_1RD0LA_0LE0RG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17639_07 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LA1LE_1LC1LF_1LG0LG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RA1RE_1RC1RF_1RG0RG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_17639_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RB_0LC0LE_1LF0RE_0LG1LA_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LB_0RC0RE_1RF0LE_0RG1RA_1RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [1] [1;0;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17639_09 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1LG_1LE0RB_0LF1RE_0LA1RG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1RG_1RE0LB_0RF1LE_0RA1LG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17639_10 : ~halts (TM_from_str "1RB0LA_0LC0LF_1RD1LB_1RE1RE_1LA0RC_0RG0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RF_1LD1RB_1LE1LE_1RA0LC_0LG0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17639_11 : ~halts (TM_from_str "1RB0LA_0LC1RF_0RF1LD_1LE0LG_1RB0LF_1LA0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_0LF1RD_1RE0RG_1LB0RF_1RA0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17639_12 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1LE---_1RA1LF_1LB1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1RE---_1LA1RF_1RB1RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17639_13 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RG_1LE---_0LF1LD_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0LG_1RE---_0RF1RD_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17639_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
