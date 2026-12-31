(* SBC7_15467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_00 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LF0RA_0LG---_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_0RG---_1RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_01 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LF0RA_0LG---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_0RG---_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_02 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LF0RA_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_03 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LF0RA_0LG---_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_0RG---_1LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15467_04 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RF_---1RF_1LE0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LF_---1LF_1RE0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15467_05 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RF_0LD0RA_0LG1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LF_0RD0LA_0RG1LF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15467_06 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA1RE_0LF0RF_1RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA1LE_0RF0LF_1LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_07 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA1RF_---0RA_0LG0LF_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA1LF_---0LA_0RG0RF_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_08 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA1RF_---0RA_0LG0LF_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA1LF_---0LA_0RG0RF_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_09 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA1RF_---0RA_0LG0LF_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA1LF_---0LA_0RG0RF_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15467_10 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA1RF_0LG0RA_---0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA1LF_0RG0LA_---0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15467_11 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LE_0LA0LE_0RF0LG_1RB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RE_0RA0RE_0LF0RG_1LB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15467_12 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LE_0LA0LF_0RF0LG_0RA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RE_0RA0RF_0LF0RG_0LA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15467_13 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LE_0LA0LG_0RF0LD_---0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RE_0RA0RG_0LF0RD_---0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15467_14 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LE_0LA0LG_0RF0LD_0LA0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RE_0RA0RG_0LF0RD_0RA0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
