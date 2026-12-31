(* SBC7_19946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19946_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LF_0RE1LG_1LF1RB_0LA1LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RF_0LE1RG_1RF1LB_0RA1RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19946_01 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RE_1LC1RA_0RC1RF_0LA0LE_0LF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19946_02 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RF_0LE0LF_1LB1RF_0LA1LF_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LF_0RE0RF_1RB1LF_0RA1RF_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19946_03 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RF_0LE0LF_1LF1RF_0LA0RD_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LF_0RE0RF_1RF1LF_0RA0LD_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19946_04 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RF_0LE0LF_1LF1RF_0LA1LF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LF_0RE0RF_1RF1LF_0RA1RF_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19946_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RF_1LE0LF_1LC0LF_0LA1LF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LF_1RE0RF_1RC0RF_0RA1RF_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19946_06 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RF_1LE0LG_0LA0LF_0LA1RB_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LF_1RE0RG_0RA0RF_0RA1LB_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19946_07 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1LE_0RE0LA_1LF0RF_0LC0LB_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1RE_0LE0RA_1RF0LF_0RC0RB_0LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19946_08 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1LE_0RE0RA_1LF0RF_0LC0LB_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1RE_0LE0LA_1RF0LF_0RC0RB_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19946_09 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1LE_0RE1RA_1LF0RF_0LC0LB_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1RE_0LE1LA_1RF0LF_0RC0RB_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19946_10 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0RD_1RC1RE_0RF---_1LG1RA_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19946_11 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0RD_1RE---_0RF0LE_1LG1RA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19946_12 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0RD_1RE---_0RF1LA_1LG1RA_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19946_13 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0RD_1RE1LA_0RF---_1LG1RA_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19946_14 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RE---_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
