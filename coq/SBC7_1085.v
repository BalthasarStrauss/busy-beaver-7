(* SBC7_1085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1085_00 : ~halts (TM_from_str "1RB0LA_0LC0LE_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1085_01 : ~halts (TM_from_str "1RB0LA_0LC0LF_1LE0RD_1RC0RA_1LG1LF_1LE---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RF_1RE0LD_1LC0LA_1RG1RF_1RE---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1085_02 : ~halts (TM_from_str "1RB0LA_0LC0LG_0LD1LC_1RD1RE_0RA0RF_1RE0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1085_03 : ~halts (TM_from_str "1RB0LA_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1085_04 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RB0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1LB0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1085_05 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RD1LB_1RE---_1LA0RF_0RB0RB_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1LD1RB_1LE---_1RA0LF_0LB0LB_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1085_06 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RD1LB_1RE---_1LA0RF_0RB1LF_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1LD1RB_1LE---_1RA0LF_0LB1RF_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1085_07 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RG0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1LG0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1085_08 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1LB_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1085_09 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1LB_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1085_10 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1LB_1RE1RA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1085_11 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1LB_1RE1RB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1085_12 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1LB_1RE1RB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1085_13 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1RC_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1085_14 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1RC_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
