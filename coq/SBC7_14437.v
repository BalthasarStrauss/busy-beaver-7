(* SBC7_14437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1RD_---1LE_1RF0LC_0LG1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1LD_---1RE_1LF0RC_0RG1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14437_01 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LB1LA_0RF0LE_0RA0LF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14437_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0RB_0RD0RA_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14437_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0RD_0RD0RA_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14437_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE1LD_0LB0LG_1RB0RE_0RA0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14437_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE1LD_1RE---_0LG0LF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE1RD_1LE---_0RG0RF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_0LE---_1RC0RB_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_0RE---_1LC0LB_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14437_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_0RF0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_0LF0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_0RF1RF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_0LF1LF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_10 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_1RB0LG_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_1LB0RG_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_11 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_1RB1RF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_1LB1LF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_12 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_1RB1RF_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_1LB1LF_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_13 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1LE---_1RE1RF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1RE---_1LE1LF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14437_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RF0LD_1RE---_0LE1LA_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LF0RD_1LE---_0RE1RA_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
