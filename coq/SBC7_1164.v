(* SBC7_1164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_1164_00 : ~halts (TM_from_str "1RB0LA_1RC0LC_1LD1RE_---0LE_0RF1LF_1LG0RB_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_1164_01 : ~halts (TM_from_str "1RB0LA_1RC0LC_1LD1RE_---0LE_0RF1LF_1LG0RB_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1164_02 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD1RF_1RE1LD_0RC1LB_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1164_03 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1164_04 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RF_0LE0RD_0RG1LB_1LD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_1164_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0LD_1LE0LF_1LC0LG_0RA0LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_1164_06 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0LD_1LE0LF_1LC1LG_0RA0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1164_07 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RA_0RG1LE_---1LF_1RB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LA_0LG1RE_---1RF_1LB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1164_08 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LF0LE_---0RC_0LG0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RF0RE_---0LC_0RG0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1164_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LF0LE_1LG0RC_1LE0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RF0RE_1RG0LC_1RE0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1164_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LF0LE_1LG0RC_1LE0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RF0RE_1RG0LC_1RE0RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_1164_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LF1LE_---1LF_0LG0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RF1RE_---1RF_0RG0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1164_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0RG1LE_---1LF_1RB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0LG1RE_---1RF_1LB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1164_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD0LF_1LE0RD_0RB1LE_1LD1LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1164_14 : ~halts (TM_from_str "1RB0LA_1RC0RC_0RD0LE_1LB0RA_---1LF_1RD1LG_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
