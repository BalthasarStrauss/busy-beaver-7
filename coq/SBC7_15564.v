(* SBC7_15564.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15564) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_---1LG_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_---1RG_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_---1LG_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_---1RG_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15564_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0LG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0RG0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15564_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0LG0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0RG0LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0LG0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0RG0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15564_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0RC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0LC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0RD0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0LD0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_0RD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_0LD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_1LG0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_1RG0RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_1RG0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_1LG0RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RF_0LC1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LF_0RC1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15564_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LF1RB_0LG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RF1LB_0RG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
