(* SBC7_17536.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17536) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LE1LB_0LG0LF_0LA---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RE1RB_0RG0RF_0RA---_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_17536_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RA_0RA1LE_1LF---_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LA_0LA1RE_1RF---_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RE_1LF1LB_1RC1LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LE_1RF1RB_1LC1RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17536_03 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RE_1LG1RE_0RB0LC_0LA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LE_1RG1LE_0LB0RC_0RA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_04 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0LC0LF_0LA---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0RC0RF_0RA---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17536_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0LA_0LE1RE_0RF1LC_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0RA_0RE1LE_0LF1RC_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17536_06 : ~halts (TM_from_str "1RB0LD_1RC1RC_0RD0RB_1LE1LF_1LA0LG_1RC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LC_0LD0LB_1RE1RF_1RA0RG_1LC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17536_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RG_1LF1LE_1LA0LF_0RD0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LG_1RF1RE_1RA0RF_0LD0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_1LF1LE_1RC---_1RC0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_1RF1RE_1LC---_1LC0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_09 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD---_1LA1RB_1LF1RB_1LG0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD---_1RA1LB_1RF1LB_1RG0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_10 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA0RF_1LC0RG_0LA1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA0LF_1RC0LG_0RA1RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_11 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LF_1LA1RB_1LC1LA_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RF_1RA1LB_1RC1RA_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17536_12 : ~halts (TM_from_str "1RB0LE_0LC0LC_1RA0LD_1LC0RE_0RG1LF_0LB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RC_1LA0RD_1RC0LE_0LG1RF_0RB0RF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_13 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0LD_1LB1LG_0LA1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0RD_1RB1RG_0RA1LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17536_14 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LA0RD_1RC0RF_1LD---_0LG1LC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RG_1RA0LD_1LC0LF_1RD---_0RG1RC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
