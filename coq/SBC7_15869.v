(* SBC7_15869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF1LD_1LG0LD_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_0RF1RD_1RG0RD_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RA0LF_1LC1LG_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LA0RF_1RC1RG_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RE1LF_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LE1RF_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RF0LD_1LC1LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LF0RD_1RC1RG_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RF0LG_0LA1LE_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LF0RG_0RA1RE_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RF0LG_0LA1RD_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LF0RG_0RA1LD_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_1RF0LG_0LA1RF_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_1LF0RG_0RA1LF_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF0LG_0RC0LD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF0RG_0LC0RD_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF0RC_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF0LC_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF0RD_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF0LD_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF0RG_0RC0LD_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF0LG_0LC0RD_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF0RG_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF0LG_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF1LB_0LG0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF1RB_0RG0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15869_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RD_0LF1LB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LD_0RF1RB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
