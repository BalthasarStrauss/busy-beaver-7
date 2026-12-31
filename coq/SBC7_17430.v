(* SBC7_17430.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17430) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17430_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LG_0LF1LE_1LC0LD_0RA---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RG_0RF1RE_1RC0RD_0LA---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17430_01 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17430_02 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17430_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LF_1LG0LF_0RD---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RF_1RG0RF_0LD---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17430_04 : ~halts (TM_from_str "1RB1LA_0LC0LC_0RD0RC_1LE1RA_0LF---_0LG0LE_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RC_0LD0LC_1RE1LA_0RF---_0RG0RE_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17430_05 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LF0LD_0RE---_1LC0RA_0LG0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_1RF0RD_0LE---_1RC0LA_0RG0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17430_06 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD1RG_1LE---_0LG0RB_0LD0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RF_1RD1LG_1RE---_0RG0LB_0RD0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17430_07 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LG---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1RG---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17430_08 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_0RA1LF_0LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_0LA1RF_0RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17430_09 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_1LF1LC_0RF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_1RF1RC_0LF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17430_10 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1RE_1LE0LB_0RA1LF_0LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1LE_1RE0RB_0LA1RF_0RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17430_11 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LG_1RE1LB_0RA0LF_1LC1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RG_1LE1RB_0LA0RF_1RC1RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17430_12 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_---1RE_1LA0RF_0LA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_---1LE_1RA0LF_0RA1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17430_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_0LF0LG_1RF1RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_0RF0RG_1LF1LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17430_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE1LF_0RB0LD_1LG0RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE1RF_0LB0RD_1RG0LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
