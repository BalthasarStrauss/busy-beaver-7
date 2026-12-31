(* SBC7_15670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15670_00 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RD1LB_0RE0RG_1LF1RC_0LB---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15670_01 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15670_02 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_0LE0RB_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_0RE0LB_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15670_03 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_0LE0RC_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_0RE0LC_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15670_04 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_0LE0RF_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_0RE0LF_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15670_05 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_1RA0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_1LA0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15670_06 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15670_07 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0LD_0RE0LG_1RF0LB_0RB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15670_08 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0LD_0RE1LG_1RF0LB_0RB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D A [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15670_09 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0LE0RC_1RF0LG_1LF0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_0RE0LC_1LF0RG_1RF0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15670_10 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE1LF_0LA0RG_0RC---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE1RF_0RA0LG_0LC---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15670_11 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE1LF_0LA1RF_0RC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE1RF_0RA1LF_0LC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15670_12 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE1LF_0LA1RG_0RC---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE1RF_0RA1LG_0LC---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15670_13 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE1LF_0LA1RG_0RC---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE1RF_0RA1LG_0LC---_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15670_14 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
