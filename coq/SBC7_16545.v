(* SBC7_16545.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16545) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16545_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF0LD_1LE0RC_1LC0LG_0LE1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF0RD_1RE0LC_1RC0RG_0RE1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16545_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF0LD_1LE1LA_0LC1LC_0RD0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF0RD_1RE1RA_0RC1RC_0LD0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16545_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF1LD_1LE---_0LB0LF_1LA0LG_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF1RD_1RE---_0RB0RF_1RA0RG_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16545_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF1LD_1LE0LG_0LB0LD_---0RA_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF1RD_1RE0RG_0RB0RD_---0LA_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16545_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF1LD_1LE1LF_0LB0LD_---0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF1RD_1RE1RF_0RB0RD_---0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16545_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RF1LD_1LE1LF_0LB1RA_---0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LF1RD_1RE1RF_0RB1LA_---0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16545_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_1LE1LA_1LF1LC_0LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_1RE1RA_1RF1RC_0RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16545_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LA1RD_0LB1LE_1RC0LF_1LD1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RA1LD_0RB1RE_1LC0RF_1RD1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16545_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_0LF1LG_0RB0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_0RF1RG_0LB0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16545_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1RE1LF_1LD1LA_0LB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1LE1RF_1RD1RA_0RB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16545_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1RE1LF_1LD1LA_0LB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1LE1RF_1RD1RA_0RB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16545_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE0LD_1LE---_1RB0LF_0LG1LC_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE0RD_1RE---_1LB0RF_0RG1RC_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16545_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE0LD_1LE---_1RB0LF_0LG1LD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE0RD_1RE---_1LB0RF_0RG1RD_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16545_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE0LD_1LE---_1RB0LF_0LG1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE0RD_1RE---_1LB0RF_0RG1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16545_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE0LD_1LE---_1RB0LF_0LG1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE0RD_1RE---_1LB0RF_0RG1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
