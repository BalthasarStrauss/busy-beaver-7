(* SBC7_4425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4425_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_1RB0RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_1LB0LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_1RB0RF_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_1LB0LF_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4425_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_0LB0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_0RB0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4425_03 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_0LB0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_0RB0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4425_04 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_05 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_06 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_08 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LF_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_09 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RF_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LF_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4425_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA1RB_1RB0RF_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA1LB_1LB0LF_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4425_13 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE1RG_1RC0LA_1RD0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4425_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE1RG_1RC0LA_1RD1LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
