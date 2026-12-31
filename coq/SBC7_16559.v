(* SBC7_16559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16559_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0RD_1LA0RE_0RB0LD_1RD---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16559_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16559_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA0RD_0RE0LD_0LC0RF_1RC---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16559_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0RE---_0LA1LC_0RE1RB_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_0LE---_0RA1RC_0LE1LB_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16559_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_0RE---_1LB1LC_0RE1RB_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_0LE---_1RB1RC_0LE1LB_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16559_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LD_1LB0RA_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16559_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE1RG_0LB0RA_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16559_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LD_1LE1LE_1LF0LA_0RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RD_1RE1RE_1RF0RA_0LB1RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16559_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LD_1LE1LE_1LF0LA_0RB1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RD_1RE1RE_1RF0RA_0LB1RA_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16559_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LD_1LE1LF_1LF0LA_0RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RD_1RE1RF_1RF0RA_0LB1RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16559_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LD_1RE0LD_1LB0RA_1RA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16559_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_1LE---_1RB0LF_1LC0RA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_1RE---_1LB0RF_1RC0LA_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16559_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LE---_1RB0LB_1RB0RA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RE---_1LB0RB_1LB0LA_0RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16559_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RA1LD_1LE---_1RB0LB_1RB0RA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1LA1RD_1RE---_1LB0RB_1LB0LA_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16559_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_0LB0RE_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
