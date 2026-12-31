(* SBC7_15483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15483_00 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LB_0LA1RB_1LG1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RB_0RA1LB_1RG1LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15483_01 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LF_0LA1RB_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RF_0RA1LB_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LA1LF_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RA1RF_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LA1LF_0RD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RA1RF_0LD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LA1RF_0LC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RA1LF_0RC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LA1RF_0LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RA1LF_0RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_06 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LA1RF_0LD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RA1LF_0RD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LA1RF_1LE0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RA1LF_1RE0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_08 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF0RE_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF0LE_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_09 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF0RE_0RD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF0LE_0LD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF1LB_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF1RB_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF1LB_1RB0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF1RB_1LB0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15483_12 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF1LF_0RD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF1RF_0LD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15483_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF1RB_0RD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF1LB_0LD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15483_14 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LG_0LF1RE_0RD1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RG_0RF1LE_0LD1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
