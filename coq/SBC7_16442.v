(* SBC7_16442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16442_00 : ~halts (TM_from_str "1RB1LF_1LC1LF_0LA1RD_---0RE_1LC1RB_0LG0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_0RA1LD_---0LE_1RC1LB_0RG0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16442_01 : ~halts (TM_from_str "1RB1LF_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16442_02 : ~halts (TM_from_str "1RB1LF_1LC1LF_0RA0LD_1LE---_1RA0RA_0LG1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_0LA0RD_1RE---_1LA0LA_0RG1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16442_03 : ~halts (TM_from_str "1RB1LF_1LC1LF_0RA0LD_1LE---_1RE0RA_0LG1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_0LA0RD_1RE---_1LE0LA_0RG1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_16442_04 : ~halts (TM_from_str "1RB1LF_1LC1LF_1RA1LD_0LE0LC_0LF0LB_1RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_1LA1RD_0RE0RC_0RF0RB_1LC0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16442_05 : ~halts (TM_from_str "1RB1LF_1LC1LF_1RF0LD_1LE---_1RA0LG_0LG1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_1LF0RD_1RE---_1LA0RG_0RG1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16442_06 : ~halts (TM_from_str "1RB1LF_1LC1LG_0RA0RD_0RB0LE_0LF0RG_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RG_0LA0LD_0LB0RE_0RF0LG_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16442_07 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LE0LD_0LC0RE_0RA1LG_1RD---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RG_1RE0RD_0RC0LE_0LA1RG_1LD---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16442_08 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RE1LD_1RE0LB_1LA0RC_1LC---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RG_1LE1RD_1LE0RB_1RA0LC_1RC---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16442_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LD0RD_1RE0RB_1LA1LA_0LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RD0LD_1LE0LB_1RA1RA_0RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16442_10 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LD0RD_1RE0RB_1LA1LA_0LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RD0LD_1LE0LB_1RA1RA_0RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16442_11 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LE0RB_1LA---_0LE0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0RE0LB_1RA---_0RE0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16442_12 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LE0RB_1LA0LC_0LG0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0RE0LB_1RA0RC_0RG0RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16442_13 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LE0RB_1LA0LC_1LG0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0RE0LB_1RA0RC_1RG0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16442_14 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0LG0RB_1LA---_0LE0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0RG0LB_1RA---_0RE0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
