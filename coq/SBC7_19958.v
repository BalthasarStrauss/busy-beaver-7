(* SBC7_19958.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19958) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_19958_00 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD0LB_1RE0LC_---0RF_0LG1RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD0RB_1LE0RC_---0LF_0RG1LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19958_01 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RE_0LE---_1RF0LB_0RC1LA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19958_02 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RG_0LE0RA_1LA1LF_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD1LG_0RE0LA_1RA1RF_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19958_03 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LE_1RE---_1LF1RA_0LC1RA_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19958_04 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LF_1RE0RA_0LC---_1LC0LF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19958_05 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19958_06 : ~halts (TM_from_str "1RB1LG_0RC1LB_1LD1RF_1LE---_0LA0RF_0LG0LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_1RD1LF_1RE---_0RA0LF_0RG0RC_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19958_07 : ~halts (TM_from_str "1RB1LG_0RC1LB_1LD1RF_1LE---_0LA0RF_1LB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_1RD1LF_1RE---_0RA0LF_1RB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19958_08 : ~halts (TM_from_str "1RB1LG_0RC1LB_1LD1RF_1LE---_0LA0RF_1LC0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_1RD1LF_1RE---_0RA0LF_1RC0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19958_09 : ~halts (TM_from_str "1RB1LG_0RC1LC_0LD0RD_1RE0LA_0RF---_1LG1RA_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19958_10 : ~halts (TM_from_str "1RB1LG_0RC1LC_0LD0RG_0RE0LE_1LD1LF_0LA---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0RD0LG_0LE0RE_1RD1RF_0RA---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19958_11 : ~halts (TM_from_str "1RB1LG_0RC1LC_0LD0RG_0RE0LE_1LF---_0LA---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0RD0LG_0LE0RE_1RF---_0RA---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_19958_12 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD---_0RE0RF_1LE0LF_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD---_0LE0LF_1RE0RF_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19958_13 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RF_---0LE_0RF1LC_0LA1RB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0LF_---0RE_0LF1RC_0RA1LB_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19958_14 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD1RE_0LE---_0RF0LB_0LA1RF_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
