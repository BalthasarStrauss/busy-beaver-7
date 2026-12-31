(* SBC7_15353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15353_00 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LA1RD_0RF0LE_0RF1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15353_01 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RF_1RE0LB_0LD0LA_0RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_1RD1LF_1LE0RB_0RD0RA_0LG1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15353_02 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_0LE0LA_1RD1RF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_0RE0RA_1LD1LF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15353_03 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_0LE0LA_1RF1RF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_0RE0RA_1LF1LF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15353_04 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_1LE0LA_1LF1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_1RE0RA_1RF1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15353_05 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_1LE0LA_1LF1RA_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_1RE0RA_1RF1LA_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15353_06 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_1LE0LA_1RA1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_1RE0RA_1LA1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15353_07 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_1LE0LA_1RA1RA_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_1RE0RA_1LA1LA_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15353_08 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD1LC_1LE0LA_1LF1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD1RC_1RE0RA_1RF1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15353_09 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RD_0LE1LB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0LD_0RE1RB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15353_10 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RD_0LE1LB_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0LD_0RE1RB_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15353_11 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RD_0LE1LG_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0LD_0RE1RG_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15353_12 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RB_0LE1RB_0RA1LA_---0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD1LB_0RE1LB_0LA1RA_---0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15353_13 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RF_0LE0RG_1RB1LA_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15353_14 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RG_0LE0RA_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD1LG_0RE0LA_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
