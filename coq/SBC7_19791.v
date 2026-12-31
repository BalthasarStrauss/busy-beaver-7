(* SBC7_19791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19791_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_1LC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_1RC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19791_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_1LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_1RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_02 : ~halts (TM_from_str "1RB1LE_1LC1RE_0RG0LD_1LE1LF_1RB0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_0LG0RD_1RE1RF_1LB0LA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19791_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LE0LD_0LC---_0LF1LG_0RA0RF_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RE0RD_0RC---_0RF1RG_0LA0LF_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19791_04 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LE0LD_0LC---_0LF1LG_0RA0RF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RE0RD_0RC---_0RF1RG_0LA0LF_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19791_05 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RD0LD_1LE1RG_0RF0RA_0RD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_19791_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_---0RD_1RF1RE_1LD0LA_0RG1RC_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_07 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB0LC_0LD0LG_0RB0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB0RC_0RD0RG_0LB0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB0LC_0LD0LG_0RB0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB0RC_0RD0RG_0LB0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB1RD_0LG0LB_0LC1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB1LD_0RG0RB_0RC1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_10 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB1RD_0LG0LB_0LC1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB1LD_0RG0RB_0RC1LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_11 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB1RD_0LG0LB_0LD1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB1LD_0RG0RB_0RD1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_12 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB1RD_0LG0LB_0LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB1LD_0RG0RB_0RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19791_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_0RB1RD_0LG0LB_0RB1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_0LB1LD_0RG0RB_0LB1LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19791_14 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LD0LC_1LE0RC_0LF0LG_0RA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RD0RC_1RE0LC_0RF0RG_0LA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
