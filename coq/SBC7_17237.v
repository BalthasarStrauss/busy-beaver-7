(* SBC7_17237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_00 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RD0RC_0RE1RD_1LF1LB_0LA---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RG_1LD0LC_0LE1LD_1RF1RB_0RA---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17237_01 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_1LB1RF_1RD1LE_---0RA_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_02 : ~halts (TM_from_str "1RB1RG_0LC0RA_0LE0RD_1LB---_1RF0RD_1RA1RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_03 : ~halts (TM_from_str "1RB1RG_0LC0RA_0LE0RD_1LB---_1RF1RB_1RA1RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17237_04 : ~halts (TM_from_str "1RB1RG_0LC0RA_0RE0LD_1LE1LB_1LF1LB_1RB---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_0LE0RD_1RE1RB_1RF1RB_1LB---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_05 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LC0LD_0LE1RC_1RF0RB_1RA---_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17237_06 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1LG1LE_0RF0RA_---1LC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RD1LC_1RG1RE_0LF0LA_---1RC_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_07 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_0LC1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_08 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_0LD1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_09 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_0LE1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_10 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_0LG1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_11 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_0RB1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_12 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_1LC1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_13 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_1LD1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17237_14 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LD1RC_1RE0LC_1LG1RF_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
