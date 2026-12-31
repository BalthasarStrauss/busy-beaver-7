(* SBC7_14197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14197_00 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RE_1LA1LG_0LF0RC_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LE_1RA1RG_0RF0LC_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14197_01 : ~halts (TM_from_str "1RB0LF_1LB1LC_1RD0LF_---0RE_0RB1LC_1LE1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1LD0RF_---0LE_0LB1RC_1RE1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_02 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_1LE1RG_0LA0RF_0RD1RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RA_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LA_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14197_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RA_0LD0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LA_0RD0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14197_05 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RA_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LA_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_06 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RA_0LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LA_0RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_08 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_0RA0LE_1LA0RF_0LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_0LA0RE_1RA0LF_0RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14197_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_1RC0LE_1LA0RA_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_1LC0RE_1RA0LA_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14197_12 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LE1LD_1RC0LE_1LA0RA_0LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RE1RD_1LC0RE_1RA0LA_0RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14197_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_0RA0LE_1LA0LG_0LD0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_0LA0RE_1RA0RG_0RD0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14197_14 : ~halts (TM_from_str "1RB0LF_1LB1RC_0LF1LD_0RA0LE_1LA0LG_0LD0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_0RF1RD_0LA0RE_1RA0RG_0RD0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
