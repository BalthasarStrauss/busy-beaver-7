(* SBC7_4753.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4753) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4753_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE1LG_1RB0LF_0LC---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE1RG_1LB0RF_0RC---_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4753_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE1LG_1RB0LF_0LC---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE1RG_1LB0RF_0RC---_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4753_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4753_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RF0LD_1LE---_1RA0LG_1LD1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_0LF0RD_1RE---_1LA0RG_1RD1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4753_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RG0LD_1LE---_1RF0LF_0LC0RA_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_0LG0RD_1RE---_1LF0RF_0RC0LA_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4753_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RA1RD_1RC1RE_1RF0LG_0LE---_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4753_06 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF0LB_1RB0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF0RB_1LB0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4753_07 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF0LC_1RB0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF0RC_1LB0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4753_08 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF0LC_1RB0LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF0RC_1LB0RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4753_09 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF0LC_1RB0LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF0RC_1LB0RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4753_10 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4753_11 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4753_12 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4753_13 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4753_14 : ~halts (TM_from_str "1RB0RA_1LC0RC_0RA0LD_0LE---_1LF1RB_1RB0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LC_0LA0RD_0RE---_1RF1LB_1LB0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
