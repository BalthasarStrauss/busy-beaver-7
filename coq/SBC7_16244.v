(* SBC7_16244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16244_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD---_1LA1LE_1LF0RG_1RG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD---_1RA1RE_1RF0LG_1LG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16244_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LG_0LA---_1LF0RC_0LA1RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RG_0RA---_1RF0LC_0RA1LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LG_0LA0RD_0LF---_1LC0LD_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RG_0RA0LD_0RF---_1RC0RD_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16244_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA1RG_1LF---_0LC0LC_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA1LG_1RF---_0RC0RC_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RB_1RB0LG_0LA---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LB_1LB0RG_0RA---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB0LF_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB0RF_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LB_0LG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RB_0RG---_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LB_0LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RB_0RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LG_0LF0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RG_0RF0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LG_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RG_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB0RD_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB0LD_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_12 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LB_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RB_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RG_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LG_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16244_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA1LB_0LB0LG_0LF0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA1RB_0RB0RG_0RF0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
