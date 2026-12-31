(* SBC7_17527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17527_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1RB1LF_0RD0RD_0LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1LB1RF_0LD0LD_0RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17527_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LA_1RE1LB_1LD0RG_0LF0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RA_1LE1RB_1RD0LG_0RF0LD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17527_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LC_0LE1LG_0RA---_0RD0RD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RC_0RE1RG_0LA---_0LD0LD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17527_03 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1LG_1RB0LF_1LA---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1RG_1LB0RF_1RA---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17527_04 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1LG_1RB0LF_1LA---_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1RG_1LB0RF_1RA---_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17527_05 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LF_0RE---_0RB0RA_0LG0LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1LD0RF_0LE---_0LB0LA_0RG0RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17527_06 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RA1LD_0LC1LE_0LA1RF_1RC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LA1RD_0RC1RE_0RA1LF_1LC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17527_07 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RA1LD_0LC1LG_---1RF_1RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LA1RD_0RC1RG_---1LF_1LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17527_08 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RB1LD_0LC1LG_0RA1RF_1RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LB1RD_0RC1RG_0LA1LF_1LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17527_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0LE_0RF0LG_0RE1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0RE_0LF0RG_0LE1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17527_10 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0RG_1RB0LF_1LB---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0LG_1LB0RF_1RB---_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17527_11 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17527_12 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17527_13 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_0RG1LE_0RA1LF_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_0LG1RE_0LA1RF_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17527_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LG_1RB0RD_0RA1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE0RG_1LB0LD_0LA1RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
