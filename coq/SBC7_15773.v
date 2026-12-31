(* SBC7_15773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1LE_0RF0LG_1LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1RE_0LF0RG_1RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_01 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1LF_0RB0LC_0RG---_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1RF_0LB0RC_0LG---_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_02 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1LF_0RB0LC_0RG---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1RF_0LB0RC_0LG---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_03 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1LF_0RB0LC_0RG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1RF_0LB0RC_0LG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1LF_0RB0LF_0RG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1RF_0LB0RF_0LG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1LG_0RF0LC_1LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1RG_0LF0RC_1RC0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1RF_0RB0LG_0RD1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1LF_0LB0RG_0LD1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_07 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1RF_0RB0LG_1LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1LF_0LB0RG_1RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_08 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_0LE1RF_0RF0LG_1LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_0RE1LF_0LF0RG_1RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15773_09 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RD_1LF1LE_0LG0RB_1RE0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LD_1RF1RE_0RG0LB_1LE0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15773_10 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RD_1LF1LE_0LG0RB_1RF0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LD_1RF1RE_0RG0LB_1LF0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LG1RB_1LE0RE_0LA0RF_0LA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RG1LB_1RE0LE_0RA0LF_0RA0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15773_12 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_0LE0RC_0RF0LG_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_0RE0LC_0LF0RG_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15773_13 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LB1RB_1LE1RF_0LA0LG_0LC0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RB1LB_1RE1LF_0RA0RG_0RC0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15773_14 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LF1RB_0LE0RF_0RC0LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RF1LB_0RE0LF_0LC0RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
