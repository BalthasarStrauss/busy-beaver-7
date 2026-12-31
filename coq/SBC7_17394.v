(* SBC7_17394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17394_00 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0RE_1LE0RE_0LB0RF_0LG1LF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0LE_1RE0LE_0RB0LF_0RG1RF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17394_01 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0LF0RE_1RF1RD_1LG0LC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0RF0LE_1LF1LD_1RG0RC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_17394_02 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_0LF1LB_0LC1RE_0RA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_0RF1RB_0RC1LE_0LA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C B [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17394_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1RG_0LB1LA_0LC0RD_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1LG_0RB1RA_0RC0LD_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17394_04 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RD_1LE0RA_1LB1RE_0RD0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1LD1LD_1RE0LA_1RB1LE_0LD0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17394_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0RC1LE_1LC1LF_1LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0LC1RE_1RC1RF_1RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17394_06 : ~halts (TM_from_str "1RB0LA_0LC---_1RF1LD_0LE0LG_1RC1RC_1LA0RE_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LF1RD_0RE0RG_1LC1LC_1RA0LE_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17394_07 : ~halts (TM_from_str "1RB0LA_0LC0LF_1RD1LB_1RE0LB_1LA0RC_0RG0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RF_1LD1RB_1LE0RB_1RA0LC_0LG0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17394_08 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1LE---_1RF1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1RE---_1LF1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17394_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17394_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RA_1RB0LE_1LF0LG_0LD1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD0LA_1LB0RE_1RF0RG_0RD1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17394_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_1LE0RF_1RB0LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_1RE0LF_1LB0RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17394_12 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_1LE1LG_1RB0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_1RE1RG_1LB0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17394_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LB_0LE0LA_1RD0RF_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RB_0RE0RA_1LD0LF_1LB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17394_14 : ~halts (TM_from_str "1RB0LB_0LB1LC_0LD0LA_1LE0RF_0RD1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB1RC_0RD0RA_1RE0LF_0LD1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
