(* SBC7_19488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RD_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LD_1LB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_01 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RE_0RB---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LE_0LB---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_02 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RE_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LE_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_03 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RE_0RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LE_0LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_04 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1RG_0LA0LF_0RA0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1LG_0RA0RF_0LA0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_05 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1RG_0LA0LF_0RA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1LG_0RA0RF_0LA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_06 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD1LE_0LA1RB_0RF0LE_0LD0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD1RE_0RA1LB_0LF0RE_0RD0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD1RE_0LA1LE_0RC0LF_0LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD1LE_0RA1RE_0LC0RF_0RD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19488_08 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE1RB_0LA0LE_0LE0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RF_1RE1LB_0RA0RE_0RE0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19488_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE1RB_0LA0LE_0LE0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RF_1RE1LB_0RA0RE_0RE0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19488_10 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_1LE1RB_0LA0LE_0LE0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RF_1RE1LB_0RA0RE_0RE0LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_11 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0LG_1RE1LF_0RF1RA_1LC0RC_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0RD0RG_1LE1RF_0LF1LA_1RC0LC_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19488_12 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RF_1LE0LC_1LF0LA_0RG0RC_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0RD0LF_1RE0RC_1RF0RA_0LG0LC_1LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19488_13 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RF_1LE0LC_1LF0LG_0RG0RC_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0RD0LF_1RE0RC_1RF0RG_0LG0LC_1LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19488_14 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LG_1RF0LE_0LC0RC_1LC0RE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0LD0RG_1LF0RE_0RC0LC_1RC0LE_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
