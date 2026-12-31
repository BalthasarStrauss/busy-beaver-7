(* SBC7_15097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_00 : ~halts (TM_from_str "1RB0RG_0LC0LF_1LE1RD_0RE0RB_1LA0RG_---1RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_15097_01 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RA0RD_1RE---_0LB1LA_1LE0RC_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_02 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RD0LD_0RE1LA_1LB1RC_0RE0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_03 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RD0LD_0RE1LF_1LB1RC_1RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_04 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RD1LB_0RE1LA_1RA1RC_0RE---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_05 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RD1LB_0RE1LC_1RA1RC_0RE---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_06 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RD1LB_0RE1LD_1RA1RC_0RE---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_07 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE1LD_1LB1LF_0RD---_0RA0LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE1RD_1RB1RF_0LD---_0LA0RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15097_08 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE1LD_1LC---_0RA1LB_1RE0LA_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE1RD_1RC---_0LA1RB_1LE0RA_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A D [0] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_09 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RG0LD_0LE0RD_1RF1LB_1RG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RF_1LG0RD_0RE0LD_1LF1RB_1LG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15097_10 : ~halts (TM_from_str "1RB0RG_0LC0LG_---0RD_1RE1LB_1RF1RA_0LD1RA_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15097_11 : ~halts (TM_from_str "1RB0RG_0LC0LG_0RD1LC_1LF1RE_1RF0LB_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15097_12 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15097_13 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RE1LD_1LB1RE_0RD1LF_---0RA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RG_1LE1RD_1RB1LE_0LD1RF_---0LA_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15097_14 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LF1RD_1RE0LC_1LD0LF_1LE1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0RF1LD_1LE0RC_1RD0RF_1RE1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
