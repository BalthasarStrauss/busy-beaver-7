(* SBC7_16032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA1RG_0LB1RC_0RE0RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA1LG_0RB1LC_0LE0LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA1RG_0LB1RC_1RC0RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA1LG_0RB1LC_1LC0LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA1RG_0LB1RF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA1LG_0RB1LF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LF_0LA1RG_1LD0RD_0RE---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RF_0RA1LG_1RD0LD_0LE---_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RA_0LF---_1LC0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LA_0RF---_1RC0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RA_0LF0RD_1LC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LA_0RF0LD_1RC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RA_0LF1LG_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LA_0RF1RG_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RA_1LF---_1LC1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LA_1RF---_1RC1LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RA_1LF0LB_1LC1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LA_1RF0RB_1RC1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RD_0RF1LG_0LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LD_0LF1RG_0RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RD_1LF---_1LC1RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LD_1RF---_1RC1LG_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RD_1LF0LB_1LC1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LD_1RF0RB_1RC1LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RD_1RE1LF_0LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LD_1LE1RF_0RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RD_1RE1LF_1LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LD_1LE1RF_1RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16032_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LG_0LA0RG_1LF---_1LC1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RG_0RA0LG_1RF---_1RC1LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
