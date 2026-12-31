(* SBC7_15463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15463_00 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LF0LE_1RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RF0RE_1LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15463_01 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LF0LE_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RF0RE_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15463_02 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LF0RE_1LG0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RF0LE_1RG0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15463_03 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LF1RE_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RF1LE_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15463_04 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG0LF_0RE---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG0RF_0LE---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15463_05 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG0LF_1RE---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG0RF_1LE---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15463_06 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG0LF_1RE---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG0RF_1LE---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15463_07 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG0RF_1RF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG0LF_1LF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15463_08 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG1LF_0LB---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG1RF_0RB---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15463_09 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG1RF_0LB---_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG1LF_0RB---_0LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15463_10 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG1RF_0LB---_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG1LF_0RB---_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15463_11 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG1RF_1LF0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG1LF_1RF0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15463_12 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0RA0LF_0LG---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0LA0RF_0RG---_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15463_13 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0RA0LF_0LG---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0LA0RF_0RG---_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15463_14 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0RA1LF_0LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0LA1RF_0RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
