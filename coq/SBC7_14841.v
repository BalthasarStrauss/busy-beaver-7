(* SBC7_14841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14841_00 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RG_0LA0RB_1LF0LC_0RE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14841_01 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RG_0LA0RB_1RF---_0LB1LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14841_02 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RG_0LA0RB_1RF---_1LB1LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14841_03 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RG_0LA0RB_1RF---_1LD1LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14841_04 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RG_0LA0RB_1RF---_1RG1LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14841_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_0LD0RG_1LE0RB_1RC1LF_0RB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_0LD1RG_1RE0LE_0RF1RC_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LA---_1RE0LD_1RF1RG_0LG1LA_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_08 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD---_0LE---_1RG1LF_0LB1LE_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD---_0RE---_1LG1RF_0RB1RE_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_09 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LA_0LE1RG_1RC1LF_0LB1RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RA_0RE1LG_1LC1RF_0RB1LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LF_0LE1RG_1RB1LC_0RA---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RF_0RE1LG_1LB1RC_0LA---_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_11 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LF_0LE1RG_1RB1LC_1RG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RF_0RE1LG_1LB1RC_1LG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_12 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LG_0LA1RE_0LF0LB_1LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RG_0RA1LE_0RF0RB_1RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_13 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14841_14 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
