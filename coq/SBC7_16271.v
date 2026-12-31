(* SBC7_16271.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16271) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LB0RB_0LF0LG_0RB0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RB0LB_0RF0RG_0LB0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LB0RB_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RB0LB_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LB0RB_0LF1LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RB0LB_0RF1RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LE0RB_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RE0LB_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LE0RB_0LF0RG_1LB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RE0LB_0RF0LG_1RB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_05 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LE0RE_0LF1LF_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RE0LE_0RF1RF_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_06 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0LE0RE_0LF1LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0RE0LE_0RF1RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD1LF_0LG---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD1RF_0RG---_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_08 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD1LF_1RG---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD1RF_1LG---_1LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16271_09 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LD1RF_0RB1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RD1LF_0LB1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16271_10 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LF0LD_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RF0RD_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16271_11 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LF0LD_1LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RF0RD_1RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16271_12 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LF0LF_0RG1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RF0RF_0LG1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16271_13 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LF0RA_0RG1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RF0LA_0LG1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16271_14 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0LC_0LF0RE_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0RC_0RF0LE_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
