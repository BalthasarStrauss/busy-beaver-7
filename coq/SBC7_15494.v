(* SBC7_15494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15494_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LF_1RD1LE_0LA0LD_0RA---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RF_1LD1RE_0RA0RD_0LA---_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15494_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LG_0RE0LE_0LA1LF_0LA---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RG_0LE0RE_0RA1RF_0RA---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15494_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LG_0RE0LF_0LA1LF_0LA---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RG_0LE0RF_0RA1RF_0RA---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15494_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA0RE_0LF1RD_1RE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA0LE_0RF1LD_1LE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1LE_0RE1RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1RE_0LE1LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1LE_0RF---_0LD0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1RE_0LF---_0RD0RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1LE_0RF1LB_0LE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1RE_0LF1RB_0RE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LC0LF_0LB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RC0RF_0RB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LC0RF_0LB1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RC0LF_0RB1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LC1RF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RC1LF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LF0LB_---0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RF0RB_---0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LF0LB_---1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RF0RB_---1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LF0LB_0LA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RF0RB_0RA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LF0LB_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RF0RB_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15494_14 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0LF0LB_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0RF0RB_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
