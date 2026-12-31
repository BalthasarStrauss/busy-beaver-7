(* SBC7_16160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA0RD_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA0LD_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA0RG_0LF---_1LC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA0LG_0RF---_1RC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA0RG_0LF---_1LC0LD_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA0LG_0RF---_1RC0RD_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA0RG_0LF0RB_1LC0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA0LG_0RF0LB_1RC0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA0RG_1RA0LF_1LC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA0LG_1LA0RF_1RC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF0LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF0RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF0RB_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF0LB_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF0RB_0RC0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF0LB_0LC0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_08 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF0RC_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF0LC_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF0RD_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF0LD_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF1LB_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF1RB_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF1LD_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF1RD_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF1LF_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF1RF_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_13 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1LG_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1RG_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16160_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA1RB_0LF0LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA1LB_0RF0RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
