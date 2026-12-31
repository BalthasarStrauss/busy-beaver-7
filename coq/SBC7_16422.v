(* SBC7_16422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_1LB0LG_0LC0RB_0LE---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_1RB0RG_0RC0LB_0RE---_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16422_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_1LE0LG_1LA0RE_0RF1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16422_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_0LE1LA_1LB0RE_1RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_0RE1RA_1RB0LE_1LB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_0RF0LG_0LB1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_0LF0RG_0RB1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16422_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_0RF0LG_0LB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_0LF0RG_0RB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_0RF0LG_0LB1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_0LF0RG_0RB1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_0RF0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_0LF0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_0RF1LC_0LB0LG_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_0LF1RC_0RB0RG_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1LA0LG_0LB1RE_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1RA0RG_0RB1LE_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1LB0LG_0LB0RA_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1RB0RG_0RB0LA_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16422_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RA0LG_0LB1RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LA0RG_0RB1LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RA0LG_0LB1RB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LA0RG_0RB1LB_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RA0LG_0LB1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LA0RG_0RB1LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RA0LG_0LB1RF_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LA0RG_0RB1LF_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16422_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RF0LD_1LE---_1RA0LG_0LB1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LF0RD_1RE---_1LA0RG_0RB1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
