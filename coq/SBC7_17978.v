(* SBC7_17978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_00 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RA_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LA_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_01 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RA_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LA_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17978_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_03 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RB_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LB_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_04 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LF_1LD0RB_1RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RF_1RD0LB_1LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_05 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1RE_1LD1LF_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1LE_1RD1RF_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17978_06 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1RF_1LD0RA_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1LF_1RD0LA_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_07 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1RF_1LD0RB_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1LF_1RD0LB_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_08 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LC1LA_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RC1RA_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_09 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LD0LE_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RD0RE_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LD0LE_1LF0RB_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RD0RE_1RF0LB_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17978_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA0LG_1LD0RA_1RB---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA0RG_1RD0LA_1LB---_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_12 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA0LG_1LD0RF_1RB---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA0RG_1RD0LF_1LB---_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA0LG_1LD0RF_1RB0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA0RG_1RD0LF_1LB0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17978_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_1LF1LD_1LB---_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_1RF1RD_1RB---_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
