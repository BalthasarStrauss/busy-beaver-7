(* SBC7_19957.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19957) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19957_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_1LB1RB_0LA1LF_0LE0RG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_1RB1LB_0RA1RF_0RE0LG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19957_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_1LB1RB_0LA1LF_0LE0RG_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_1RB1LB_0RA1RF_0RE0LG_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19957_02 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_1LB1RB_0LA1LF_0LE0RG_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_1RB1LB_0RA1RF_0RE0LG_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19957_03 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD---_1LE1RB_0LF0LE_1RB1LA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD---_1RE1LB_0RF0RE_1LB1RA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19957_04 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD0RD_0RE0LA_1LA---_1LC1RA_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19957_05 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD0RD_0RE0LA_1LA---_1LG1RA_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19957_06 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LC0LD_1RB0LE_1LF1RC_1LD0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RC0RD_1LB0RE_1RF1LC_1RD0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19957_07 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RE_0LE0RA_1RB0LB_0LC---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19957_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RE_0LE1RA_1RB0LB_0LC---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19957_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RG_0LE---_1LB1LA_0LA0LC_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19957_10 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0LA_1LE0LA_0LF1LG_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD0RA_1RE0RA_0RF1RG_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19957_11 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD0LA_1LE0LA_1LF1LG_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD0RA_1RE0RA_1RF1RG_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19957_12 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD1LC_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD1RC_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19957_13 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD1LC_1LE0LA_1LF1LA_1RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD1RC_1RE0RA_1RF1RA_1LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19957_14 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD---_0LE1RA_1RF1LD_0RA0LF_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
