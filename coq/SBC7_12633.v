(* SBC7_12633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12633_00 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12633_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RA0LD_1LE---_1RF0RA_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LA0RD_1RE---_1LF0LA_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12633_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB1RE_0RD1LF_0LA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE1RD_1LB1LE_0LD1RF_0RA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12633_03 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA1RD_0RE0LC_0LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA1LD_0LE0RC_0RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12633_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RE1RD_0RB0LC_0LF1LF_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0LE1LD_0LB0RC_0RF1RF_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12633_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RF1LD_1RE---_1LA0RF_0RB0LE_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12633_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RF1LD_0RE0RA_0RF0LB_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12633_07 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LG_0LA0RE_---1LF_0LA0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RG_0RA0LE_---1RF_0RA0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12633_08 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12633_09 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0LG_1LF1LE_0LC0LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0RG_1RF1RE_0RC0RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12633_10 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LC1LD_0LE0LG_1LF0RA_1RE---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RC1RD_0RE0RG_1RF0LA_1LE---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12633_11 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LE_0LC---_1LF0LG_0RA1RC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12633_12 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RF_0LE---_0RE1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12633_13 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RG_0LA0RB_---0LF_0RC0LF_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12633_14 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD---_1LE0RG_1RD0LF_1LD0LE_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD---_1RE0LG_1LD0RF_1RD0RE_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.
