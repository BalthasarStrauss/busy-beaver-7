(* SBC7_19652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19652_00 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RF0LD_1LE0RC_1LA0LA_1RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19652_01 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RF0LD_1LE0RC_1LA0LA_1RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19652_02 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC1LD_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19652_03 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19652_04 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LC_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19652_05 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA0LG_1LB0RB_0RE0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA0RG_1RB0LB_0LE0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19652_06 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RF1RD_0LA1LG_1LB0RB_0RE0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LF1LD_0RA1RG_1RB0LB_0LE0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19652_07 : ~halts (TM_from_str "1RB1LE_0LC1RG_1RF1RD_0LA---_1LB0RB_0LB0LD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LG_1LF1LD_0RA---_1RB0LB_0RB0RD_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19652_08 : ~halts (TM_from_str "1RB1LE_0LC1RG_1RF1RD_0LA---_1LB0RB_0RE0LD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LG_1LF1LD_0RA---_1RB0LB_0LE0RD_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19652_09 : ~halts (TM_from_str "1RB1LE_0RC---_0LC1RD_0RE0LG_1LF1LB_0LA0RD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RC1LD_0LE0RG_1RF1RB_0RA0LD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19652_10 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0LB_0LA0LE_0RF0LG_1RG1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0RB_0RA0RE_0LF0RG_1LG1RF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19652_11 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0LB_0LA0RG_0RF0LG_1RG1LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0RB_0RA0LG_0LF0RG_1LG1RF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19652_12 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0RE_0LA0RG_1LD1RF_0RE1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0LE_0RA0LG_1RD1LF_0LE1RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19652_13 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0RE_0LA0RG_1LD1RF_0RE1LC_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0LE_0RA0LG_1RD1LF_0LE1RC_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19652_14 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0RF_0RE0LF_1LF0LB_0LA1RG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0LF_0LE0RF_1RF0RB_0RA1LG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
