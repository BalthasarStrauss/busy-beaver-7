(* SBC7_16525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16525_00 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_1LF1LA_1RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_1RF1RA_1LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16525_01 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_1LF1LC_1RC---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_1RF1RC_1LC---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16525_02 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_1LF1LG_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_1RF1RG_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16525_03 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LC_1LE0LA_0LF1LG_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RC_1RE0RA_0RF1RG_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16525_04 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RE_0LE---_0RF1LF_1LA0RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16525_05 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RF_0LE---_0LA1LE_0RE1RB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LF_0RE---_0RA1RE_0LE1LB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_16525_06 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD1RF_1LE0LA_0LF0LE_0RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD1LF_1RE0RA_0RF0RE_0LA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [0] [0] [1;0] [0] [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16525_07 : ~halts (TM_from_str "1RB1LG_0RC0RD_0RD0LE_1LE0RF_0LF1LB_1RE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_0LD0RE_1RE0LF_0RF1RB_1LE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16525_08 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LC_0RE---_1RF0RG_1LF0LA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RC_0LE---_1LF0LG_1RF0RA_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16525_09 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16525_10 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16525_11 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0RA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0LA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16525_12 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0RA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0LA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16525_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_1RE0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_1LE0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16525_14 : ~halts (TM_from_str "1RB1LG_0RC0RE_0LD0RA_1LE0LD_1RF1LC_---0LA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0RD0LA_1RE0RD_1LF1RC_---0RA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
