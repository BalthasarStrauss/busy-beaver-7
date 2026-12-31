(* SBC7_14341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14341_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1LE_0LE1RB_0RF1LC_0LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD1RE_0RE1LB_0LF1RC_0RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14341_01 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1RE_0LE1RB_0RF1LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14341_02 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD---_0RE0LB_1RF0RA_1LA1LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD---_0LE0RB_1LF0LA_1RA1RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E A [0] [1] [1;0;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14341_03 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD---_0RE0LB_1RF0RA_1LA1LD_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD---_0LE0RB_1LF0LA_1RA1RD_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E A [0] [1] [1;0;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14341_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD---_0RE0LB_1RF0RA_1LA1LD_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD---_0LE0RB_1LF0LA_1RA1RD_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E A [0] [1] [1;0;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14341_05 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14341_06 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RF_1LE0RG_0RF1RB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14341_07 : ~halts (TM_from_str "1RB0LG_0RC0LC_0RD0LA_1LE1RB_1LF1LD_1LC---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RC_0LD0RA_1RE1LB_1RF1RD_1RC---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14341_08 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RE_0LE---_0RF1LF_0LA0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14341_09 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RE_0LE0LE_0RF1LF_0LA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14341_10 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RF_0LE0RA_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14341_11 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0LA_1RE0RC_1LF1LA_1LB1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD0RA_1LE0LC_1RF1RA_1RB1RF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14341_12 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0RF_1LE0LC_---1LF_1RA0RE_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14341_13 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD1LF_0RE1LB_1RF1RB_0LA---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD1RF_0LE1RB_1LF1LB_0RA---_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14341_14 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD---_0RE1LG_1RF0LA_1LD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_0RD---_0LE1RG_1LF0RA_1RD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
