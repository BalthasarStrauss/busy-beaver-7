(* SBC7_15382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15382_00 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0RF_1LB0RE_1RC0LD_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15382_01 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0RF_1LB0RE_1RC0LD_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15382_02 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1LG_0RE0RD_1LF0RA_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_1LD1RG_0LE0LD_1RF0LA_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A E [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15382_03 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0RG_1LF0RE_1RD1LE_1LB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0LG_1RF0LE_1LD1RE_1RB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15382_04 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0RG_1LF1RE_1RC0RB_0LB1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0LG_1RF1LE_1LC0LB_0RB1RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15382_05 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD1LF_1LC0RE_1RD1LE_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD1RF_1RC0LE_1LD1RE_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15382_06 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD0RD_0LE1RF_1RF1LB_0RC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD0LD_0RE1LF_1LF1RB_0LC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_15382_07 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD0LB_1RF0RE_0RC1LC_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD0RB_1LF0LE_0LC1RC_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_15382_08 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD0LB_1RF0RE_0RC1LC_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD0RB_1LF0LE_0LC1RC_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15382_09 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD1LB_1RE0RD_1RF1RG_0RB0LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15382_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD0RB_1RE1LD_1RF0RC_1RA0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C B [1] [0] [1;1;1] [0] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15382_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD0RB_1RE1RB_0RF0RE_1LB1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15382_12 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD1LE_1RE1LF_0RF---_1LB0RC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0RD1RE_1LE1RF_0LF---_1RB0LC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15382_13 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1LE0RE_0LF0RB_1RC1LD_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1RE0LE_0RF0LB_1LC1RD_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15382_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1RF1RE_0LE0RD_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1LF1LE_0RE0LD_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
