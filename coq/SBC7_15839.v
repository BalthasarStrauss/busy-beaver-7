(* SBC7_15839.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15839) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15839_00 : ~halts (TM_from_str "1RB1LE_0LC0LC_1LA1RD_0RE1LG_1LF0RC_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RC_1RA1LD_0LE1RG_1RF0LC_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_01 : ~halts (TM_from_str "1RB1LE_0LC0LD_---1RD_0RE0LF_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_---1LD_0LE0RF_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_02 : ~halts (TM_from_str "1RB1LE_0LC0LD_0LA1RD_0RE0LF_1LF0RC_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0RA1LD_0LE0RF_1RF0LC_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_03 : ~halts (TM_from_str "1RB1LE_0LC0LD_0LA1RD_0RE0LG_1LC0LF_0RA---_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0RA1LD_0LE0RG_1RC0RF_0LA---_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15839_04 : ~halts (TM_from_str "1RB1LE_0LC0LD_0LA1RD_0RE0LG_1LF0RC_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0RA1LD_0LE0RG_1RF0LC_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15839_05 : ~halts (TM_from_str "1RB1LE_0LC0LD_0LF1RD_0RE0RA_1LF1LA_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0RF1LD_0LE0LA_1RF1RA_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_06 : ~halts (TM_from_str "1RB1LE_0LC0LD_0LF1RD_0RE0RB_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0RF1LD_0LE0LB_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15839_07 : ~halts (TM_from_str "1RB1LE_0LC0LD_0RE1RD_0RC1LB_1LF1LD_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0LE1LD_0LC1RB_1RF1RD_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15839_08 : ~halts (TM_from_str "1RB1LE_0LC0LD_0RE1RD_0RC1LB_1LF1RD_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0LE1LD_0LC1RB_1RF1LD_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_09 : ~halts (TM_from_str "1RB1LE_0LC0LD_0RF1RD_0RE0LF_1LF0LG_0LA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_0LF1LD_0LE0RF_1RF0RG_0RA1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15839_10 : ~halts (TM_from_str "1RB1LE_0LC0LD_1LD1RD_0RE---_1LF0RG_0LA0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_1RD1LD_0LE---_1RF0LG_0RA0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_11 : ~halts (TM_from_str "1RB1LE_0LC0LD_1LG1RD_0RE0RA_0LF1RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_1RG1LD_0LE0LA_0RF1LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_12 : ~halts (TM_from_str "1RB1LE_0LC0LD_1RB1RD_0RE0LF_1LF0RF_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_1LB1LD_0LE0RF_1RF0LF_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_13 : ~halts (TM_from_str "1RB1LE_0LC0LD_1RD0RB_0RE0LF_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_1LD0LB_0LE0RF_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15839_14 : ~halts (TM_from_str "1RB1LE_0LC0LD_1RD0RB_0RE0LG_1LF0RF_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RD_1LD0LB_0LE0RG_1RF0LF_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
