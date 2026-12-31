(* SBC7_14663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LC---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RC---_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LB_0RD0LF_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RB_0LD0RF_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LB_0RD0LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RB_0LD0RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14663_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC---_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1RE1LF_0LD0LD_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1LE1RF_0RD0RD_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1RE1LF_0LD0RG_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1LE1RF_0RD0LG_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14663_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LB_0RD0LG_1LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RB_0LD0RG_1RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LF_0LC0LE_0RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RF_0RC0RE_0LA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14663_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LF_0RD0LG_1LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RF_0LD0RG_1RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14663_14 : ~halts (TM_from_str "1RB0RC_1LC0RC_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
