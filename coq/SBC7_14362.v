(* SBC7_14362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_14362_00 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RA_1LE1RA_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LA_1RE1LA_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14362_01 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14362_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14362_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RG_1RB1LF_---0LD_1LA0LB_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LG_1LB1RF_---0RD_1RA0RB_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14362_04 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1LA_0LB1RB_1RD0LF_0LA0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1RA_0RB1LB_1LD0RF_0RA0LE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14362_05 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1LA_0LB1RB_1RD0LF_0LA0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1RA_0RB1LB_1LD0RF_0RA0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14362_06 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1LA_0LB1RB_1RD0LF_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1RA_0RB1LB_1LD0RF_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14362_07 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1LA_0RB0RA_0LF0RE_1RB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1RA_0LB0LA_0RF0LE_1LB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14362_08 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1LA_0RB1RA_0LF0RE_1RB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1RA_0LB1LA_0RF0LE_1LB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14362_09 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1LF_1RE0LB_0LA1RC_1LD0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1RF_1LE0RB_0RA1LC_1RD0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14362_10 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RB_0LE0RB_1RC0RF_1LG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14362_11 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14362_12 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1LB---_0LF0LA_0RA0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LF_1RB---_0RF0RA_0LA0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14362_13 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1LB1LE_0LC0LA_1LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LF_1RB1RE_0RC0RA_1RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14362_14 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1LB1LE_1LF0LA_0RA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LF_1RB1RE_1RF0RA_0LA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
