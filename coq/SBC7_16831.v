(* SBC7_16831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16831_00 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RD_0LE1LB_1RB1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_01 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RD_0LE1RB_0RF1LC_0LA---_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LD_0RE1LB_0LF1RC_0RA---_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_02 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16831_03 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RG_0LE---_0RG1LF_0LB1LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LG_0RE---_0LG1RF_0RB1RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16831_04 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RG_0LE---_1RB1LF_0LB1LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LG_0RE---_1LB1RF_0RB1RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16831_05 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RG_1LA0LE_---1LF_0LB1LD_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LG_1RA0RE_---1RF_0RB1RD_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_06 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1LA_0LE---_0RG1LF_0LB1LA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1RA_0RE---_0LG1RF_0RB1RA_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_07 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1LA_0LE---_1RA1LF_0LB1LA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1RA_0RE---_1LA1RF_0RB1RA_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_08 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1LA_0LE---_1RB1LF_0LB1LA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1RA_0RE---_1LB1RF_0RB1RA_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_09 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1LE_0LE---_0RG1LF_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1RE_0RE---_0LG1RF_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_10 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1LE_0LE---_1RB1LF_0LB1LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1RE_0RE---_1LB1RF_0RB1RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16831_11 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE---_1RA1LF_0LG0RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_12 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE0LA_0RB0LF_1RC0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16831_13 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_0LE0LA_0RB0LF_1RC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16831_14 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_1LE---_0RB1RF_0RC0LF_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
