(* SBC7_17898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LF_1LC0LG_1LC0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RF_1RC0RG_1RC0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17898_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17898_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17898_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17898_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17898_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LE_0RA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RE_0LA1RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17898_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LG_0RA0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RG_0LA0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17898_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_0LC0LG_0RA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_0RC0RG_0LA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17898_13 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_0LC0LE_---1LF_0RG1LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LB_1RD1LA_0RC0RE_---1RF_0LG1RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17898_14 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_0LC0LE_---1LF_1RA1LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LB_1RD1LA_0RC0RE_---1RF_1LA1RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [0] [0] [0] [0] [1;0] [1;1] [0;0] [1;1] [1;0] 15000%N. Qed.
