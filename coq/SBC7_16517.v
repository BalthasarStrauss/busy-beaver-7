(* SBC7_16517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE---_1LF1LA_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE---_1RF1RA_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE1LG_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE1RG_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE1RF_1LF1RD_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE1LF_1RF1LD_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RA_0RE1LC_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LA_0LE1RC_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RA_0RE1RF_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LA_0LE1LF_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16517_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0RC_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0LC_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RC_0RE1LG_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LC_0LE1RG_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RC_0RE1RF_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LC_0LE1LF_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RD_0RE1RF_1LF1RD_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LD_0LE1LF_1RF1LD_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16517_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RF_1LE---_1LG0RB_0RE1RD_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16517_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD---_1LD1RE_1RA0RB_0LA0RA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_16517_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LA_0RE1LB_1LD1LE_1LB0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RA_0LE1RB_1RD1RE_1RB0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_16517_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LA_0RE1LB_1LE0LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RA_0LE1RB_1RE0RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_16517_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LA_0RE1LB_1LE0LF_1LB0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RA_0LE1RB_1RE0RF_1RB0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16517_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LD_1LE1LA_0LF0RC_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RD_1RE1RA_0RF0LC_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
