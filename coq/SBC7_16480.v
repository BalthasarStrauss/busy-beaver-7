(* SBC7_16480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16480_00 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_0LE1RA_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LE1RD_0RE1LA_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_01 : ~halts (TM_from_str "1RB1LG_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD0LA_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16480_02 : ~halts (TM_from_str "1RB1LG_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD0RA_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0LA_0RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_16480_03 : ~halts (TM_from_str "1RB1LG_0LC0LA_0RE0LD_1RC1LB_1RF0RC_1LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16480_04 : ~halts (TM_from_str "1RB1LG_0LC0LA_0RF1RD_0RE---_1LF1RC_0LA0RD_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16480_05 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA0RD_1RE0RC_0RF1LB_1LC0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA0LD_1LE0LC_0LF1RB_1RC0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16480_06 : ~halts (TM_from_str "1RB1LG_0LC0LB_0LA0RD_1RE1RB_0RF1LB_1LC0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_0RA0LD_1LE1LB_0LF1RB_1RC0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_07 : ~halts (TM_from_str "1RB1LG_0LC0LC_0LF1RD_0RE0LA_1LC0RC_1RB1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RC_0RF1LD_0LE0RA_1RC0LC_1LB1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16480_08 : ~halts (TM_from_str "1RB1LG_0LC0LD_1LE0RD_0LE1LB_0RF1LA_1RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RD_1RE0LD_0RE1RB_0LF1RA_1LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_16480_09 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RF1LD_1LE0RE_1LB0LG_0RA0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_0LF1RD_1RE0LE_1RB0RG_0LA0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_10 : ~halts (TM_from_str "1RB1LG_0LC0LE_1LB0RD_1RC1LB_1LF0LA_1RC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1RB0LD_1LC1RB_1RF0RA_1LC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_11 : ~halts (TM_from_str "1RB1LG_0LC0LE_1RF1LD_1LE0RE_0LC1RF_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_12 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LA0RD_1RE0LC_1LB1RB_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RA0LD_1LE0RC_1RB1LB_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_13 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LA0RD_1RE0LC_1LB1RB_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RA0LD_1LE0RC_1RB1LB_1RD1LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16480_14 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LA0RD_1RE1RB_1LB1RB_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RA0LD_1LE1LB_1RB1LB_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
