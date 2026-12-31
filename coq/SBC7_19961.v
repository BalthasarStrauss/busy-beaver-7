(* SBC7_19961.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19961) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19961_00 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LA_1LE0RC_---1LF_1LB0LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RA_1RE0LC_---1RF_1RB0RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19961_01 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0LA_1LE0RC_---1LF_1LB0LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0RA_1RE0LC_---1RF_1RB0RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19961_02 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD1LC_1LE0RC_---1LF_1LB0LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD1RC_1RE0LC_---1RF_1RB0RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19961_03 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD1LC_1LE0RC_---1LF_1LB0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD1RC_1RE0LC_---1RF_1RB0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_19961_04 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD0RA_1LE0RF_0LF1LD_1LA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD0LA_1RE0LF_0RF1RD_1RA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_05 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RA_0LA0LF_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LA_0RA0RF_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_06 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RA_0LA0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LA_0RA0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_07 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RC_0LA0LF_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LC_0RA0RF_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_08 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RC_0LA0LF_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LC_0RA0RF_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19961_09 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RC_0LA0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LC_0RA0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_10 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RG_0LA0LF_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LG_0RA0RF_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_11 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RG_0LA0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LG_0RA0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_12 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RG_0LA1LE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LG_0RA1RE_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_13 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RG_0LA1RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LG_0RA1LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19961_14 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD---_1LE1LA_0LF0RG_0LA1RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD---_1RE1RA_0RF0LG_0RA1LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
