(* SBC7_16465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16465_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RD0RC_0LA0RE_0LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LD0LC_0RA0LE_0RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RD0RC_0LA0RE_0LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LD0LC_0RA0LE_0RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RD0RC_0LA0RE_0LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LD0LC_0RA0LE_0RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16465_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RE0RC_0LA0RE_0LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LE0LC_0RA0LE_0RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_0RF0RC_0LA0RE_0LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_0LF0LC_0RA0LE_0RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_05 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1LB0RC_0LA0RE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1RB0LC_0RA0LE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_06 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1LF0RC_0LA0RE_0LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1RF0LC_0RA0LE_0RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_07 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1RC0RC_0LA0RE_0LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1LC0LC_0RA0LE_0RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16465_08 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1RC0RC_0LA0RE_0LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1LC0LC_0RA0LE_0RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_09 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1RC0RC_0LA0RE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1LC0LC_0RA0LE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1RE0RC_0LA0RE_0LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1LE0LC_0RA0LE_0RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16465_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LE_1RF0RC_0LA0RE_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RE_1LF0LC_0RA0LE_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16465_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1LF_---0RE_0LA1LE_0LB0RD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1RF_---0LE_0RA1RE_0RB0LD_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16465_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_1LE1LF_0LF0LA_0LB0RF_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_1RE1RF_0RF0RA_0RB0LF_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16465_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_1LE1LF_0LF0LA_0LB0RF_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_1RE1RF_0RF0RA_0RB0LF_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
