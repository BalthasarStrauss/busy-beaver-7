(* SBC7_16185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_00 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1LG_0LF0RB_0RC0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1RG_0RF0LB_0LC0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_01 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1LG_0LF1LA_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1RG_0RF1RA_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_02 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1LG_0LF1LB_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1RG_0RF1RB_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_03 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1LG_0LF1LF_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1RG_0RF1RF_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_04 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1LG_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1RG_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_05 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RA_0LF0RB_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LA_0RF0LB_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_06 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RA_0LF0RC_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LA_0RF0LC_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_07 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RG_0LF0RC_0RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LG_0RF0LC_0LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_08 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RG_0LF1LB_0RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LG_0RF1RB_0LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_09 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RD_0LA1RG_0LF1LF_0RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LD_0RA1LG_0RF1RF_0LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16185_10 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RE_0LA---_0LF1RG_0RC0LD_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LE_0RA---_0RF1LG_0LC0RD_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16185_11 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RE_0RD0RE_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LE_0LD0LE_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16185_12 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RE_0RD1LB_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LE_0LD1RB_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_13 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF0RB_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF0LB_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16185_14 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF0RC_1LC0LD_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF0LC_1RC0RD_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
