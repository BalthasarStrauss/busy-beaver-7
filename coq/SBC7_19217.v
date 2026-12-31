(* SBC7_19217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_00 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB0RG_0LC1RF_0RA0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB0LG_0RC1LF_0LA0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_1RA0LE_1LC1RF_0RD0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_03 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_1RA0LE_1LC1RF_0RD0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19217_04 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LD_1RA0LF_0LD0RC_1RB1LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_05 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_1LB0LB_0LC1RF_1LE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_1RB0RB_0RC1LF_1RE0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_06 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0RD_1RB1LE_0LF0RC_1RA0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19217_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RB0LF_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LB0RF_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19217_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RB1LC_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LB1RC_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19217_09 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RB1LF_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LB1RF_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19217_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RB1LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LB1RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19217_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LF_0RA---_1LC1LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RF_0LA---_1RC1RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19217_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RA0LD_1LE0RF_1LF0LF_0LC1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LA0RD_1RE0LF_1RF0RF_0RC1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19217_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD0RD_1LB1RE_1LF0RA_1LC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD0LD_1RB1LE_1RF0LA_1RC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19217_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD0RD_1LB1RE_1LF0RA_1RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD0LD_1RB1LE_1RF0LA_1LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
