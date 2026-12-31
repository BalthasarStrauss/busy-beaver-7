(* SBC7_17912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17912_00 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1RF_1RF1LB_0RA---_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1LF_1LF1RB_0LA---_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17912_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1RF_1RF1LG_0RA---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1LF_1LF1RG_0LA---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RC1LF_0LG1LB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LC1RF_0RG1RB_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RC1LF_0LG1LB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LC1RF_0RG1RB_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RC1LF_0LG1LB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LC1RF_0RG1RB_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RF1LG_0RE0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LF1RG_0LE0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RF1LG_1RF0LD_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LF1RG_1LF0RD_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17912_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0LD_1LE1LA_1RA0LF_0LC1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0RD_1RE1RA_1LA0RF_0RC1RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17912_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0LD_1LE1LA_1RA0LF_0LC1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0RD_1RE1RA_1LA0RF_0RC1RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RE0LD_1LE1LA_1RC1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LE0RD_1RE1RA_1LC1RF_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RE0LD_1LE1LF_1RC1LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LE0RD_1RE1RF_1LC1RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RF0LD_1LE0LC_1RC1LG_1LA---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LF0RD_1RE0RC_1LC1RG_1RA---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RF0LD_1LE0LC_1RC1LG_1LA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LF0RD_1RE0RC_1LC1RG_1RA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RF0LD_1LE1LA_0LC1LG_1RC---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LF0RD_1RE1RA_0RC1RG_1LC---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17912_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RF0LD_1LE1LA_0LC1LG_1RC---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LF0RD_1RE1RA_0RC1RG_1LC---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
