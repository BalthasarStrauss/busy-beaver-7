(* SBC7_15253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LF_1LE0LB_0RA1LC_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RF_1RE0RB_0LA1RC_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LF_1LE0LB_0RA1LC_1RG---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RF_1RE0RB_0LA1RC_1LG---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_02 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_1LF1LC_1RD0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_1RF1RC_1LD0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_03 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LB1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RB1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_04 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0RF_1LE0LB_0RA1LC_1LD1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0LF_1RE0RB_0LA1RC_1RD1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_05 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1LF_1LE0LB_0RA1LC_0RG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1RF_1RE0RB_0LA1RC_0LG---_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_06 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1LF_1LE0LB_1RB1LC_0RF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1RF_1RE0RB_1LB1RC_0LF0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_07 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1LF_1LE0LB_1RB1LC_0RG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1RF_1RE0RB_1LB1RC_0LG---_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_08 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1LF_1LE0LB_1RB1LC_1RF0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1RF_1RE0RB_1LB1RC_1LF0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15253_09 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1RF_1LE0LB_1RB1LC_1LD1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1LF_1RE0RB_1LB1RC_1RD1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15253_10 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_1LE0LF_0RA0LD_0RD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_1RE0RF_0LA0RD_0LD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15253_11 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_1LE0LF_0RA0LD_0RD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_1RE0RF_0LA0RD_0LD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15253_12 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_1LE0LF_0RA0LD_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_1RE0RF_0LA0RD_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15253_13 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_1LE0LF_0RA0LD_0RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_1RE0RF_0LA0RD_0LE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15253_14 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LC1LD_1LE0LF_0RA0LD_1RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_1RC1RD_1RE0RF_0LA0RD_1LE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.
