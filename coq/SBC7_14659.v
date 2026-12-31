(* SBC7_14659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14659_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LA1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RA1LG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LG0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RG0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RG0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LE_1LG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RE_1RG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LG_1LA0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RG_1RA0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LF_0LC0LG_1LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RF_0RC0RG_1RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14659_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_0LC0LE_0LG1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_0RC0RE_0RG1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14659_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_0LC0LE_1LA0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_0RC0RE_1RA0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14659_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_0LC0LE_1LA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_0RC0RE_1RA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14659_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_0LC0LE_1LA0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_0RC0RE_1RA0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14659_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LG_0LC0LE_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RG_0RC0RE_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
