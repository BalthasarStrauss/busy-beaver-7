(* SBC7_13676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13676_00 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE0RG_1LA1LF_0LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE0LG_1RA1RF_0RA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13676_01 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE1LF_---1RC_0LG0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_0RG0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13676_02 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_---1LF_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13676_03 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_0RG1LF_0LE0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_0LG1RF_0RE0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13676_04 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_1RG1LF_0LE0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13676_05 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1LF_1RG1LF_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13676_06 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_---1LF_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_---1RF_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13676_07 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_1LE1RF_0RG1LF_0LE0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_1RE1LF_0LG1RF_0RE0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13676_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1LA_0LE0RB_0RF1LF_1RG---_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_0RD1RA_0RE0LB_0LF1RF_1LG---_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13676_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1LA_0LE0RB_0RG0LF_1LA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_0RD1RA_0RE0LB_0LG0RF_1RA---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13676_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1LA_0LE0RB_0RG0LF_1LB---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_0RD1RA_0RE0LB_0LG0RF_1RB---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13676_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1LA_0LE0RB_1RF1LF_1RG---_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_0RD1RA_0RE0LB_1LF1RF_1LG---_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13676_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_0LD1RA_0RE1LD_1LF1RF_0LA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13676_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_---1RF_0RA0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13676_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_---1RF_0RA0RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
