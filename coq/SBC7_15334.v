(* SBC7_15334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15334_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1LE_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15334_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1LE_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15334_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1RG_0RF---_1LB1RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15334_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1LD_0RA1RG_0RF---_1LD1RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15334_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RE1RD_0LA---_0RF0LA_1LB1RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15334_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_1RF0LD_1LA---_0RF1LE_1LG1RB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1LF0RD_1RA---_0LF1RE_1RG1LB_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_15334_06 : ~halts (TM_from_str "1RB1LB_0LC0RF_0RE0LD_0RE1LA_1LA1RG_1LF1LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_0LE0RD_0LE1RA_1RA1LG_1RF1RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15334_07 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_0LC1LF_1RG0RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_0RC1RF_1LG0LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15334_08 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_0RG1RE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_0LG1LE_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15334_09 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_0RG1RE_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_0LG1LE_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15334_10 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_1LG1RE_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_1RG1LE_0RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15334_11 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC1LB_1RE0RG_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC1RB_1LE0LG_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15334_12 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC1LB_1RE0RG_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC1RB_1LE0LG_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15334_13 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC1LG_0RG1RE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC1RG_0LG1LE_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15334_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC1RG_1RE0RG_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC1LG_1LE0LG_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
