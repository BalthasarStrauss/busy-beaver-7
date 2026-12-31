(* SBC7_20165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LG0RA_1LE0RF_1RB1LE_0LE1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_0RG0LA_1RE0LF_1LB1RE_0RE1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20165_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0LD_1LE1LB_0LF1RC_1RA0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0RD_1RE1RB_0RF1LC_1LA0LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20165_02 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0LD_1LE1LB_1LA1RC_1RA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0RD_1RE1RB_1RA1LC_1LA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20165_03 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0LD_1LE1LB_1RD1RC_1RA0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0RD_1RE1RB_1LD1LC_1LA0LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_04 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_0RC1LA_0LE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_0LC1RA_0RE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_05 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_0RG1LA_0LE1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_0LG1RA_0RE1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_06 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LA_0LE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RA_0RE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_07 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LA_0LE1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RA_0RE1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LA_0LE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RA_0RE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LA_0LE1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RA_0RE1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LA_0LE1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RA_0RE1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_11 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LA_0LE1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RA_0RE1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_12 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LE_0LE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RE_0RE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LE_0LE1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RE_0RE1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20165_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LG0RA_1LE0RF_1RB1LE_0LE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RF_1RG0LA_1RE0LF_1LB1RE_0RE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
