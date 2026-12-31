(* SBC7_15569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15569_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LF_0LA1RB_0RC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RF_0RA1LB_0LC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15569_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LF_0LA1RB_0RC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RF_0RA1LB_0LC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15569_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LG_0LF1RB_0RD0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RG_0RF1LB_0LD0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15569_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LG_0LF1RB_0RG0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RG_0RF1LB_0LG0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15569_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LG_0LF1RB_1RB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RG_0RF1LB_1LB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15569_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RA_0LA1RB_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LA_0RA1LB_0RG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15569_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RE_0LA1RB_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LE_0RA1LB_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15569_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0RD1LE_0LA0LF_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0LD1RE_0RA0RF_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15569_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0RD1LE_0LA0LF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0LD1RE_0RA0RF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15569_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RG_0RD0LE_0RF---_1LG0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LG_0LD0RE_0LF---_1RG0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15569_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RG_0RD1LE_0RB---_0LA0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LG_0LD1RE_0LB---_0RA0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15569_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RG_1RE0LG_0RA1LF_---0LA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LG_1LE0RG_0LA1RF_---0RA_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15569_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD1LE_0LA0RG_0RE1RB_0LD0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD1RE_0RA0LG_0LE1LB_0RD0LC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15569_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD1LE_0LA1RE_0RF0LG_1LA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD1RE_0RA1LE_0LF0RG_1RA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15569_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD1LE_0LA1RG_1RB---_0LA0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD1RE_0RA1LG_1LB---_0RA0LF_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
