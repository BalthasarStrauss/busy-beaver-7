(* SBC7_17726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17726_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RA_1LE0RG_0RC1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LA_1RE0LG_0LC1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17726_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1LF_0LA1RF_0LB1LC_0RD0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1RF_0RA1LF_0RB1RC_0LD0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17726_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_0LA0RG_0LB1LC_0RD1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LF_0RA0LG_0RB1RC_0LD1RD_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17726_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LG_1LE0LF_0RA1LC_0LE0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RG_1RE0RF_0LA1RC_0RE0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17726_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LG_1LE0LF_0RA1LC_0LE1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RG_1RE0RF_0LA1RC_0RE1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17726_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA0LA_1LA1LC_0RD1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD1LF_0RA0RA_1RA1RC_0LD1RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17726_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0LG_1RA1LC_1RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0RG_1LA1RC_1LB1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17726_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0LG_1RE1LC_1RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_0RA0RG_1LE1RC_1LB1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17726_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_1LA0LD_1LF1LC_1RE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LG_1RA0RD_1RF1RC_1LE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17726_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0LF_1LD1LG_0LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0RF_1RD1RG_0RA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17726_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA0RC_1LF0LG_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA0LC_1RF0RG_0RA0RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17726_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RA_1LA1RG_1LF0RC_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LA_1RA1LG_1RF0LC_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17726_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_1RE0LG_1LF1LE_0LD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_1LE0RG_1RF1RE_0RD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17726_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LG_1LE1RB_1LF1LC_0RD1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RG_1RE1LB_1RF1RC_0LD1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17726_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1LC0LB_1LF1LA_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1RC0RB_1RF1RA_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
