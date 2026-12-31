(* SBC7_15578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_00 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1LG_0RF0LD_0RD1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1RG_0LF0RD_0LD1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_01 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0LE_0LA1RB_0RF0LG_1LE0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0RE_0RA1LB_0LF0RG_1RE0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15578_02 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RF_0LE0LG_0RE1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LF_0RE0RG_0LE1RF_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_15578_03 : ~halts (TM_from_str "1RB1LC_0RC1RA_1LD0RG_0LE0RC_1LF0LE_0LA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LA_1RD0LG_0RE0LC_1RF0RE_0RA---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D F [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_04 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0RF_0RE0LF_1LD1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD0LF_0LE0RF_1RD1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_05 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0RF_0RE0LF_1LF0RB_0LA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD0LF_0LE0RF_1RF0LB_0RA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_06 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0RF_0RE0LG_1LF0LB_0LA1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD0LF_0LE0RG_1RF0RB_0RA1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15578_07 : ~halts (TM_from_str "1RB1LC_0RC1RB_0RD0LE_1LE1LA_0LF0RC_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0LD0RE_1RE1RA_0RF0LC_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_08 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RD_0LA0LE_0RF---_1RG0LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LD_0RA0RE_0LF---_1LG0RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15578_09 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_0RD1LE_0LA1RF_0LB1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LE_0LD1RE_0RA1LF_0RB1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_10 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1LE_0LA0RE_1RF0LG_0LB0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD1RE_0RA0LE_1LF0RG_0RB0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15578_11 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1LE_0LA0RF_1RF---_0LB0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD1RE_0RA0LF_1LF---_0RB0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15578_12 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LG_1LE1RB_---0LF_0LA0LE_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RG_1RE1LB_---0RF_0RA0RE_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15578_13 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD1LG_1LE1RB_---0LF_0LA0LE_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD1RG_1RE1LB_---0RF_0RA0RE_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15578_14 : ~halts (TM_from_str "1RB1LC_0RC1RC_0LD0RE_1LB0LF_1LF1RG_0LA---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LC_0RD0LE_1RB0RF_1RF1LG_0RA---_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
