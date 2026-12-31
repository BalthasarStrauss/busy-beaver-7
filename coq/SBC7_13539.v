(* SBC7_13539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_00 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_0RB0LA_1RD1LB_0RG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_0LB0RA_1LD1RB_0LG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_01 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LG0RD_0LA1LE_0RB---_0LG0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RG0LD_0RA1RE_0LB---_0RG0LF_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RA0LD_1LE---_1RB0LG_0LG1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LA0RD_1RE---_1LB0RG_0RG1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13539_03 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RA0LD_1LE---_1RB0RB_0LG1RE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LA0RD_1RE---_1LB0LB_0RG1LE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13539_04 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RA0LD_1LE---_1RB0RB_0LG1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LA0RD_1RE---_1LB0LB_0RG1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_05 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1RE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1LE_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_06 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13539_07 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RE1LD_1LE0LG_1RF1LF_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LE1RD_1RE0RG_1LF1RF_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13539_08 : ~halts (TM_from_str "1RB0LC_1LC1LF_1LD0RA_1RE1LG_---0RF_1RC0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13539_09 : ~halts (TM_from_str "1RB0LC_1LC1LF_1LD0RA_1RE1LG_---0RF_1RC0RE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13539_10 : ~halts (TM_from_str "1RB0LC_1LC1LF_1LF0RD_---1RE_1LA1RB_1RE0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_1RF0LD_---1LE_1RA1LB_1LE0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_11 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RE0RD_---0RB_0LB1LA_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_1LE0LD_---0LB_0RB1RA_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13539_12 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LD0RD_1RF1LE_0LF1LG_0RB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RD0LD_1LF1RE_0RF1RG_0LB0RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_13 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE0LD_0RE---_1RF1LB_0RB0LA_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE0RD_0LE---_1LF1RB_0LB0RA_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13539_14 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE0LD_0RE0RC_1RF1LB_0RB0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE0RD_0LE0LC_1LF1RB_0LB0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
