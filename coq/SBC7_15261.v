(* SBC7_15261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15261_00 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE0LG_0LF0RC_1LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE0RG_0RF0LC_1RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_01 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE0LG_0LF0RC_1LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE0RG_0RF0LC_1RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_02 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LA_0LF0RC_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RA_0RF0LC_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_03 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LA_0LF0RG_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RA_0RF0LG_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_04 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LC_0LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RC_0RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_05 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LC_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RC_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_06 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LC_0LF0RC_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RC_0RF0LC_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_07 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LC_0LF0RG_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RC_0RF0LG_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_08 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LF_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RF_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_09 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LF_0LF0RC_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RF_0RF0LC_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15261_10 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1LG_0LF0RC_1LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1RG_0RF0LC_1RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_11 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1RA_0LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1LA_0RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_12 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1RA_0LF0RC_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1LA_0RF0LC_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_13 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1RA_0LF1LG_1LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1LA_0RF1RG_1RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15261_14 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1RB_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1LB_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
