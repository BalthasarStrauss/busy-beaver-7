(* SBC7_17601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17601_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0LF_1RA1LC_0RD0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0RF_1LA1RC_0LD0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17601_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_0LA0RG_1LF1LD_0LA0LD_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_0RA0LG_1RF1RD_0RA0RD_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17601_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RC_1LA1RC_1RC1LF_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LC_1RA1LC_1LC1RF_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17601_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_1LA1LC_1LF0LA_1RA1LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_1RA1RC_1RF0RA_1LA1RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17601_04 : ~halts (TM_from_str "1RB0LE_0RC0LA_1RD1RG_1LA0RA_1LF0RA_0LA0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RA_1LD1LG_1RA0LA_1RF0LA_0RA0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17601_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_0LA---_1LD1LG_1RB1LG_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LF_0RA---_1RD1RG_1LB1RG_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F B G [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17601_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA0RF_0LA1RC_1LB1LF_1RC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RA0LF_0RA1LC_1RB1RF_1LC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_17601_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RF_0LA0LG_1RA1LC_0LE1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LF_0RA0RG_1LA1RC_0RE1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17601_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_1LE0RG_0RC1LF_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LA_1RE0LG_0LC1RF_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E A [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17601_09 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0LA_0LB1LC_0RD0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LF_0RA0RA_0RB1RC_0LD0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17601_10 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0LA_0LB1LC_0RD1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LF_0RA0RA_0RB1RC_0LD1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17601_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0LB_1RC0RA_0LG1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0RB_1LC0LA_0RG1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17601_12 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RG_1LA0RC_1LB1LF_0LA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LG_1RA0LC_1RB1RF_0RA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17601_13 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RA_1LA0LG_1LF1LD_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LA_1RA0RG_1RF1RD_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17601_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LG_1LE0LF_0RA0LC_0LE0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RG_1RE0RF_0LA0RC_0RE0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
