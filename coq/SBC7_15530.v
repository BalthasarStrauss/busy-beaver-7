(* SBC7_15530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA1RE_1RF0LG_0LF0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA1LE_1LF0RG_0RF0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA1RG_0RA---_0LF0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA1LG_0LA---_0RF0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA1RG_0RA---_0LF0RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA1LG_0LA---_0RF0LA_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA1RG_1RF0LD_0LF0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA1LG_1LF0RD_0RF0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LE_0LA1RG_1RF0LD_0LF0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RE_0RA1LG_1LF0RD_0RF0LA_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0LE_0RF---_0LG1LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0RE_0LF---_0RG1RF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1LE_0RB---_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1RE_0LB---_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1RE_0LB1LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1LE_0RB1RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1RE_0LC1LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1LE_0RC1RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1RE_0LC1LB_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1LE_0RC1RB_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1RE_0LE1LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1LE_0RE1RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1RE_0LE1LB_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1LE_0RE1RB_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15530_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1RE_1LB0LG_0LA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1LE_1RB0RG_0RA0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15530_13 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LE0LG_0RF1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RE0RG_0LF1RF_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15530_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LE1RB_1LG1LF_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RE1LB_1RG1RF_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
