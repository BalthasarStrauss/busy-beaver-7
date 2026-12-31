(* SBC7_17711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17711_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LF_1LB0LB_0RF1LD_1RD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RF_1RB0RB_0LF1RD_1LD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17711_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RA_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LA_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17711_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RA_0LE0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LA_0RE0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17711_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RE_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LE_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17711_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LA_1RE1LB_1LD0RG_0LD0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RA_1LE1RB_1RD0LG_0RD0LD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17711_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LC_0LE1LF_1RF---_0LG0LB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RC_0RE1RF_1LF---_0RG0RB_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17711_06 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1LG_1RB0LF_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1RG_1LB0RF_1RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17711_07 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LG0RD_1LE0RE_0LF0RE_1LA---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RG0LD_1RE0LE_0RF0LE_1RA---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17711_08 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LG1LD_0LE---_1LF0RC_1LA1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RG1RD_0RE---_1RF0LC_1RA1RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17711_09 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_0LE1RA_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_0RE1LA_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17711_10 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RD_1RE0LF_1RB1RA_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LD_1LE0RF_1LB1LA_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17711_11 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RA1LD_0LC1LE_0LA1RF_1RC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LA1RD_0RC1RE_0RA1LF_1LC0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17711_12 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RF0RD_1LB1LA_---0RC_1LG1RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_1LF0LD_1RB1RA_---0LC_1RG1LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17711_13 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LG0RD_0LA0LE_1RF---_0RB1RC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RG_0RG0LD_0RA0RE_1LF---_0LB1LC_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17711_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0LG_1RB0LF_1LB---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0RG_1LB0RF_1RB---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
