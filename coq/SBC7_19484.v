(* SBC7_19484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_00 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---0LG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---0RG_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_02 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_03 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---0RG_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---0LG_0RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_04 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_05 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---1LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---1RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_06 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---1LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---1RG_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_07 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_---1RG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_---1LG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_08 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_0LG0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_0RG0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_09 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_0RG0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_0LG0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_10 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LD_0RG1LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RD_0LG1RF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_11 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LF_0LA0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RF_0RA0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_12 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LF_0LA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RF_0RA1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_13 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LF_0RG1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RF_0LG1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19484_14 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_0LA0LE_0RA0LG_---0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_0RA0RE_0LA0RG_---0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
