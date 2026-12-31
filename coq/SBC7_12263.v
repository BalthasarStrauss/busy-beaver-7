(* SBC7_12263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_12263_00 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE---_0LF0LD_1RB1LC_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE---_0RF0RD_1LB1RC_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_12263_01 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE---_0LF0LD_1RG1LC_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE---_0RF0RD_1LG1RC_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_12263_02 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE---_0LF0LD_1RG1LC_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE---_0RF0RD_1LG1RC_0LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_12263_03 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE---_0LF0LD_1RG1LC_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE---_0RF0RD_1LG1RC_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_12263_04 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RA_1LE0RC_1LF0LC_1LB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12263_05 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12263_06 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD1RA_1LE0RF_1RF1LF_0LD1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12263_07 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1RE0RB_1LF1LD_1RC0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12263_08 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1RE0RB_1LF1LD_1RC0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12263_09 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1RE0RB_1LF1LD_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12263_10 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1RE0RB_1LF1LD_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12263_11 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LB0LD_1LE1RA_1RF1LC_1RA0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12263_12 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1LF_0LE0RB_1RB1LD_0RA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12263_13 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1LF_0LE0RB_1RB1LD_0RA---_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12263_14 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1LF_0LE0RB_1RB1RC_0RA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
