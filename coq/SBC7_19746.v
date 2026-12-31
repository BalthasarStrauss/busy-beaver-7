(* SBC7_19746.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19746) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19746_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RB_0LA0LF_1LD1LB_0LA1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LB_0RA0RF_1RD1RB_0RA1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19746_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RD_0RE0LF_1LF0LB_0LA0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LD_0LE0RF_1RF0RB_0RA0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19746_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RD_0RE0LF_1LF1LB_0LA0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD1LD_0LE0RF_1RF1RB_0RA0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19746_03 : ~halts (TM_from_str "1RB1LE_0RC1RA_0RD1LC_1LE0LA_1LF0RA_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_0LD1RC_1RE0RA_1RF0LA_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19746_04 : ~halts (TM_from_str "1RB1LE_0RC1RA_0RD1LC_1LE0LA_1LF1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_0LD1RC_1RE0RA_1RF1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19746_05 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA0LF_1LD0LG_0RA---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA0RF_1RD0RG_0LA---_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19746_06 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA1RB_1LD0LF_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA1LB_1RD0RF_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19746_07 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA1RB_1LD0LF_0LG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA1LB_1RD0RF_0RG0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19746_08 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA1RB_1LD0LF_1LG0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA1LB_1RD0RF_1RG0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19746_09 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA1RB_1LD0LF_1LG0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA1LB_1RD0RF_1RG0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19746_10 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0LA_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0RA_1RA0LC_1RF0RG_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19746_11 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD0LA_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD0RA_1RA0LC_1RF0RG_---1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19746_12 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD1LC_1LA0RC_0LF0LG_---1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD1RC_1RA0LC_0RF0RG_---1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19746_13 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD1LC_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD1RC_1RA0LC_1RF0RG_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19746_14 : ~halts (TM_from_str "1RB1LE_0RC1RA_1RD1LC_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1LD1RC_1RA0LC_1RF0RG_---1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
