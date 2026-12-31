(* SBC7_17802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17802_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE1LF_1RC1RC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE1RF_1LC1LC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17802_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RC_0RC1LE_0LD1LA_---0RC_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LC_0LC1RE_0RD1RA_---0LC_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17802_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LB0RD_1LE1RB_1LF0RC_0LB1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RB0LD_1RE1LB_1RF0LC_0RB1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17802_03 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RA_0RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LA_0LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17802_04 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RA_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LA_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_17802_05 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RG_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LG_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A F D [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17802_06 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LC_1LE0RB_1LB0LF_0LE---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RC_1RE0LB_1RB0RF_0RE---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17802_07 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1RE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1LE0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17802_08 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0LA_1LA0LA_0RA0LF_1LB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0RA_1RA0RA_0LA0RF_1RB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17802_09 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0LA_1LA1LB_0RA0LF_1LB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0RA_1RA1RB_0LA0RF_1RB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17802_10 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0LA_1LA1LB_1RA0LF_1LB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0RA_1RA1RB_1LA0RF_1RB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17802_11 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0LA_1LA1LE_0RA0LF_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0RA_1RA1RE_0LA0RF_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17802_12 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LD1LE_0LA0LF_0RE---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0LE_1RD1RE_0RA0RF_0LE---_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17802_13 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1LB0LB_0LD0LA_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LF_1RB0RB_0RD0RA_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17802_14 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD1RF_1LB0LB_0LD0LA_1RB0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD1LF_1RB0RB_0RD0RA_1LB0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
