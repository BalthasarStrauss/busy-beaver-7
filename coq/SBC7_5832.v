(* SBC7_5832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5832_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1RG_1RE0LE_0RF1LB_1LG1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5832_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD0LC_0LE---_1LF1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5832_02 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD0LC_1LE---_1RF1RB_1RE0LG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5832_03 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD0LE_0LE---_1LF1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5832_04 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD0LE_1LB---_1LF1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5832_05 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD1LE_1LB---_1RF1RB_1RE0LG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5832_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_0RD1LE_1LE---_1RF1RB_1RE0LG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5832_07 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD---_1LE0RB_1RG0LF_1LD1RD_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5832_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0LG_0LE---_1RB0LF_1LG0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0RG_0RE---_1LB0RF_1RG0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5832_09 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0LG_0LE0LD_1RF0LC_1LC---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0RG_0RE0RD_1LF0RC_1RC---_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5832_10 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5832_11 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5832_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5832_13 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5832_14 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RD_1RA---_0LF0LF_1LG0LC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
