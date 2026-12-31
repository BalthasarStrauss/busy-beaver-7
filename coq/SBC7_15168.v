(* SBC7_15168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15168_00 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1LD_0RB0LG_0LF1RD_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA---_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA---_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15168_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LD_1RA0LF_0RD0RC_1RB1LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_---0LD_1RE0LE_1RB0LA_1RD0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15168_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_---1LD_1RD1LE_1LB1LA_0LD0LF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_---1RD_1LD1RE_1RB1RA_0RD0RF_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat A E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15168_05 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RB1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LB1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15168_06 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RE1LC_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LE1RC_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15168_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_1RE1LB_0RA---_0RE1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_1LE1RB_0LA---_0LE1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD0RD_1LA1LE_0RF---_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD0LD_1RA1RE_0LF---_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_09 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF0LD_0RE---_0RF---_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RF0RD_0LE---_0LF---_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF0LD_0RE---_1LD0RF_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RF0RD_0LE---_1RD0LF_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF1LD_0RE---_---0RF_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RF1RD_0LE---_---0LF_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF1LD_0RE---_0RF0LD_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RF1RD_0LE---_0LF0RD_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF1LD_0RE---_1LA0RE_1LA1RG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RF1RD_0LE---_1RA0LE_1RA1LG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15168_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD0LD_1RE0LE_1RB0LA_---0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
