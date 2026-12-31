(* SBC7_19389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19389_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_0LE0RF_1RF1LC_0RC0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD1LF_0RE0LF_1LF1RC_0LC0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19389_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_1RE0RG_0RB1RC_0RD1LF_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D C [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19389_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_1RE0RG_1RB1RC_0RD1LF_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D C [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19389_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_1RE0RG_1RB1RC_0RD1LF_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19389_04 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG1LD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG1RD_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19389_05 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0RD_1RG0LE_1LF1RC_0RE1LD_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19389_06 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LF_1LD0RE_1RD1RF_1LG0RC_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RF_1RD0LE_1LD1LF_1RG0LC_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19389_07 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LE_0LA1RE_1RF0LC_1RA1RG_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19389_08 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1RE_1RF0RE_0RD0LE_1LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19389_09 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1RE_1RF0RE_0RD0LE_1LG0RA_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19389_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1RG_1RF0RE_0RD0LB_1LE0RA_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19389_11 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LG_1RE1LA_1LB0RF_1RE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RG_1LE1RA_1RB0LF_1LE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19389_12 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD1LF_1LB1RE_0RC1RG_0LB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1LD1RF_1RB1LE_0LC1LG_0RB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19389_13 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RD_1RF0RB_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LD_1LF0LB_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19389_14 : ~halts (TM_from_str "1RB1LC_0LA0LB_0LD0LG_0RE0RD_1RF1RB_1LB1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_0RD0RG_0LE0LD_1LF1LB_1RB1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
