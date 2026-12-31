(* SBC7_15481.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15481) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_00 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_01 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15481_02 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_04 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15481_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_06 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RA0LB_0LG---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LA0RB_0RG---_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_08 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LG---_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0RB_0RG---_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15481_09 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LG---_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0RB_0RG---_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15481_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0LG---_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0RB_0RG---_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_11 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_0RG---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0RB_0LG---_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15481_12 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0LB_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0RB_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_13 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC0RF_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC0LF_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15481_14 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RD_0LA1RE_0RC1LB_0RF0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LD_0RA1LE_0LC1RB_0LF0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
