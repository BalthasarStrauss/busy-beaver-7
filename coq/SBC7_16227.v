(* SBC7_16227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA---_0LF1LG_0RC0LD_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA---_0RF1RG_0LC0RD_0LC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA---_0LF1RB_0RC0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA---_0RF1LB_0LC0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16227_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA---_1LF0LF_0RB1LD_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA---_1RF0RF_0LB1RD_0LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16227_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0LD_1LF---_1LC1RD_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0RD_1RF---_1RC1LD_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0LD_1LF1LB_1LC1RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0RD_1RF1RB_1RC1LD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF---_1LC0LD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF---_1RC0RD_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16227_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RE_1LF0RB_0LC0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LE_1RF0LB_0RC0RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16227_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RE_1LF0RB_0LC0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LE_1RF0LB_0RC0RD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16227_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RE_1LF0RB_1RB0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LE_1RF0LB_1LB0RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16227_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RF_1LF---_0LC0RB_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LF_1RF---_0RC0LB_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16227_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RF_1LF---_1RB0RB_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LF_1RF---_1LB0LB_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16227_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RG_1LF---_0LC0LD_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LG_1RF---_0RC0RD_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA1LB_0LF0RD_0RC0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA1RB_0RF0LD_0LC0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA1LB_0LF1LA_0RC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA1RB_0RF1RA_0LC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16227_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA1LC_0LF---_1RC0LD_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA1RC_0RF---_1LC0RD_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
