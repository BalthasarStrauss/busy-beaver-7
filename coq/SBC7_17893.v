(* SBC7_17893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_00 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LF_0RA0RA_0LC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RF_0LA0LA_0RC0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_01 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LF_0RA0RA_0LC0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RF_0LA0LA_0RC0LG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_02 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LF_0RA0RA_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RF_0LA0LA_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0000 d1a=1 *)
Lemma sbc7_17893_03 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LF_0RC0RA_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RF_0LC0LA_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [1;0;1;0] [0;0;0;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_04 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0LF0RA_0LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0RF0LA_0RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_05 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0LF0RA_0LC0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0RF0LA_0RC0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_06 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0LF0RA_0LC0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0RF0LA_0RC0LG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_08 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_10 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_11 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_12 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_13 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17893_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC0LG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
