(* SBC7_15946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_0LG---_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0RG---_1LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_0RF1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0LF1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_0RG---_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0LG---_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_0RG---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0LG---_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_0RG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_0LG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1LG1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1RG1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1RE1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1LE1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1RF0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1LF0RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15946_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0RD_0LB1LF_1RF1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0LD_0RB1RF_1LF1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
