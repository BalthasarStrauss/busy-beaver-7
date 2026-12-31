(* SBC7_16426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LD_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RD_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LD_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RD_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LF_0LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LF_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LF_0LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1LF_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1RF_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1RC_0LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1LC_0RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1RC_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1LC_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16426_08 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_0LA1RC_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_0RA1LC_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16426_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1LE_1RA---_0LC0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0RD1RA_0LA1RE_1LA---_0RC0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16426_10 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RA1LD_0LE0LG_1RE0LF_0LC1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LA1RD_0RE0RG_1LE0RF_0RC1LG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16426_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RA1LD_0LE1LF_1RE0LF_0LC1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LA1RD_0RE1RF_1LE0RF_0RC1LG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16426_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_0LE0LG_0RF---_0RF0LC_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_0RE0RG_0LF---_0LF0RC_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16426_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_1RE0LG_0LA1LB_---0LC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_1LE0RG_0RA1RB_---0RC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16426_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_1RE0LG_1LD1LB_---0LC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_1LE0RG_1RD1RB_---0RC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
