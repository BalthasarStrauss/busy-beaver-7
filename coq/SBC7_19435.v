(* SBC7_19435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19435_00 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1LE_0RF---_0LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1RE_0LF---_0RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19435_01 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19435_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE0LG_0RF1LC_0LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE0RG_0LF1RC_0RA0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19435_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE1RB_0RF1RF_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE1LB_0LF1LF_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19435_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE1RB_0RF1RF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE1LB_0LF1LF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19435_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE1RB_0RG1RF_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE1LB_0LG1LF_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19435_06 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE1RB_1RB1RF_0LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE1LB_1LB1LF_0RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19435_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE1RB_1RB1RF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE1LB_1LB1LF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19435_08 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LE1RG_1RB1RF_0LA---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RE1LG_1LB1LF_0RA---_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_19435_09 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0RE1RB_0LF1LF_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0LE1LB_0RF1RF_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19435_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0RE1RB_1LG1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0LE1LB_1RG1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19435_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LF_0LA0RD_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RF_0RA0LD_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19435_12 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LF_0LA0RD_1RA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RF_0RA0LD_1LA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19435_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LF_0LA0RE_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RF_0RA0LE_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19435_14 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0LF_0LA0RE_1RA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0RF_0RA0LE_1LA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
