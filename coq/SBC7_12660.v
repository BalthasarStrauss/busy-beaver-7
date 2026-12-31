(* SBC7_12660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12660_00 : ~halts (TM_from_str "1RB---_1LC---_1RF0LD_0LE0RG_0RC0LB_1LE0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1LF0RD_0RE0LG_0LC0RB_1RE0LG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12660_01 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12660_02 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LF_1LG0LC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RF_1RG0RC_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12660_03 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12660_04 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12660_05 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB1LB_0LG1LD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB1RB_0RG1RD_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12660_06 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB1LG_0LE0LA_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB1RG_0RE0RA_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12660_07 : ~halts (TM_from_str "1RB---_1LC0LA_0LE0RD_0LE0RD_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RE0LD_0RE0LD_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12660_08 : ~halts (TM_from_str "1RB---_1LC0LA_0LF0RD_0LE0RD_1RF1LB_0RG0LG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RF0LD_0RE0LD_1LF1RB_0LG0RG_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12660_09 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LB_1RE1LF_0RA0RF_1RB0RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RB_1LE1RF_0LA0LF_1LB0LG_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12660_10 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0RB_0RE0LD_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_12660_11 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE1LB_0RD0LF_1RA0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE1RB_0LD0RF_1LA0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12660_12 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1LD_0LE0LB_1LF0RG_1LG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE1RD_0RE0RB_1RF0LG_1RG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12660_13 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_0LE0LB_1LF0RG_0RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LF1RD_0RE0RB_1RF0LG_0LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12660_14 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LF1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
