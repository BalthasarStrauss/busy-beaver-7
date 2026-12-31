(* SBC7_15333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_1RF0LG_1LG1LB_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_1LF0RG_1RG1RB_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA0LF_1RF1RB_1LG1RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA0RF_1LF1LB_1RG1LD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA1LC_1RF0RG_1LD1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA1RC_1LF0LG_1RD1RB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA1LC_1RF0RG_1LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA1RC_1LF0LG_1RD1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA1LC_1RF1RB_1LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA1RC_1LF1LB_1RD1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15333_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA---_0RF1LE_0LG1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA---_0LF1RE_0RG1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15333_06 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA---_1RG0RF_1LG1LA_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA---_1LG0LF_1RG1RA_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15333_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA---_1RG0RF_1LG1LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA---_1LG0LF_1RG1RA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15333_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LA1LA_0RG1RF_1RA0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RA1RA_0LG1LF_1LA0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_15333_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LD1LC_0LE0LA_1RA0RF_0LE1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RD1RC_0RE0RA_1LA0LF_0RE1LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15333_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LE0RD_1RE---_0LA1RF_0RG0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_11 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LF0LD_1LA0RA_1RC0RG_1LE1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RF0RD_1RA0LA_1LC0LG_1RE1RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LF0LD_1LA0RA_1RC1LE_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RF0RD_1RA0LA_1LC1RE_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_13 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LF0LD_1LA0RA_1RC1LE_1LG1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RF0RD_1RA0LA_1LC1RE_1RG1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15333_14 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LF0LD_1LA0RF_1RC1LE_1RB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RF0RD_1RA0LF_1LC1RE_1LB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
