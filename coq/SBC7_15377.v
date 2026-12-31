(* SBC7_15377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15377_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE0LG_1RF1LB_0RC1RD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE0RG_1LF1RB_0LC1LD_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15377_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15377_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF0RB_0RC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF0LB_0LC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15377_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF0RG_0RC0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF0LG_0LC0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15377_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF1LB_0RC0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF1RB_0LC0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15377_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1LB_0LD0LC_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1RB_0RD0RC_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15377_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1LB_0LD0LD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1RB_0RD0RD_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15377_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1LB_0RC0LD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1RB_0LC0RD_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15377_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1LC_0RC0LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1RC_0LC0RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15377_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1LC_0RC0LB_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1RC_0LC0RB_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15377_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RE_1LE1LB_1RF0LC_0RG0RC_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LE_1RE1RB_1LF0RC_0LG0LC_1RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;0] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_15377_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_0LF1RG_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_0RF1LG_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_15377_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_0LF1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_0RF1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_15377_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_0LF1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_0RF1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B C [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15377_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_0LG1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_0RG1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
