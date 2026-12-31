(* SBC7_15625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_00 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0LD_1LC0LA_1LF0RG_0RE1LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0RE0RD_1RC0RA_1RF0LG_0LE1RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_01 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0LD_1LC0LA_1LF0RG_1LG1LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0RE0RD_1RC0RA_1RF0LG_1RG1RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_02 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0LD_1LC0LA_1LF0RG_1RG1LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0RE0RD_1RC0RA_1RF0LG_1LG1RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15625_03 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0RD_0RF0LB_1RF1RB_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15625_04 : ~halts (TM_from_str "1RB1LC_1LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15625_05 : ~halts (TM_from_str "1RB1LC_1LC---_1LF1LD_1RE1RA_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15625_06 : ~halts (TM_from_str "1RB1LC_1LC---_1RC0LD_1LE1RE_0RF1RA_0RG0LB_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15625_07 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0LC_0RE0RF_0RA0LF_1LG0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LD0RC_0LE0LF_0LA0RF_1RG0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A F G [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_08 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RF_0RD1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LF_0LD1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_09 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RF_1LF1LB_1RD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LF_1RF1RB_1LD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_10 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RF_1LF1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LF_1RF1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_11 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RG_1LF1LB_1RD---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LG_1RF1RB_1LD---_1LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15625_12 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RG_1LF1LB_1RD---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LG_1RF1RB_1LD---_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15625_13 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15625_14 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
