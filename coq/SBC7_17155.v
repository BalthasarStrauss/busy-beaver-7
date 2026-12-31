(* SBC7_17155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17155_00 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LG_0LE0RA_0LA1LE_0RG0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17155_01 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LG_1LE0LD_0LA1LE_0RD0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_02 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RG_1RE0LA_0LA0RB_0LG0LB_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_03 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RG_1RE0LF_0LF0LB_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_04 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LG0LB_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_05 : ~halts (TM_from_str "1RB1RF_0RC0LA_0LD---_0RE0LF_1LA0RF_0RG1RC_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17155_06 : ~halts (TM_from_str "1RB1RF_0RC0LA_0LD0RD_1RE---_0RF0LE_1LG1RA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17155_07 : ~halts (TM_from_str "1RB1RF_0RC0LA_0LD0RD_1RE---_0RF0LF_1LG1RA_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_08 : ~halts (TM_from_str "1RB1RF_0RC0LA_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_09 : ~halts (TM_from_str "1RB1RF_0RC0LA_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17155_10 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LC1LD_0LE0LG_1LA0RA_1RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RC1RD_0RE0RG_1RA0LA_1LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17155_11 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LC1LD_0LE0LG_1LA0RF_1RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RC1RD_0RE0RG_1RA0LF_1LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17155_12 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LC1LD_0LE0LG_1LF0RA_1RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RC1RD_0RE0RG_1RF0LA_1LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17155_13 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LC1LD_0LE0LG_1LF0RF_1RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RC1RD_0RE0RG_1RF0LF_1LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17155_14 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD---_1LE1RG_1LA0RF_0RD0LF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
