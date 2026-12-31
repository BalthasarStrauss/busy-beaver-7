(* SBC7_20081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20081_00 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RG1LD_0RE0LB_0LG0LF_1RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20081_01 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RG1LD_0RE0LB_1RA0LF_1RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20081_02 : ~halts (TM_from_str "1RB1RC_0LC0LE_0RF1LD_1RE0LB_0RG1RB_0LD---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20081_03 : ~halts (TM_from_str "1RB1RC_0LC0LE_1LF0RD_1LE0RA_0RA---_1LG1LC_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RE_1RF0LD_1RE0LA_0LA---_1RG1RC_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20081_04 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RD1LB_0RA0RE_0RF0LD_1RG1RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20081_05 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RE1LD_1RE0LB_0RG0LF_---1RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20081_06 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RE1RD_0LE---_0RG1LF_0LB0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20081_07 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RF0LD_1LE0RG_1LB---_0RD1RB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1LF0RD_1RE0LG_1RB---_0LD1LB_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20081_08 : ~halts (TM_from_str "1RB1RC_0LC0LG_0LF0LD_1LE1LB_0RA1LB_0RG1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_0RF0RD_1RE1RB_0LA1RB_0LG1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20081_09 : ~halts (TM_from_str "1RB1RC_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_20081_10 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RE1LD_0LB0RC_0RF---_1RA0RG_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20081_11 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RE1LD_0LB1RD_0RF---_0RA0RE_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20081_12 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RE1LD_1LB1RB_0RF0RE_1LB0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_20081_13 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RF1LD_1RE0LB_1RA0RB_0RE---_0LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20081_14 : ~halts (TM_from_str "1RB1RC_0LC0RA_0LB1RD_1LE0LG_1RB0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0RB1LD_1RE0RG_1LB0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
