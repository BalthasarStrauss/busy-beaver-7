(* SBC7_5095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5095_00 : ~halts (TM_from_str "1RB0RC_0LA0LF_0RD0LG_1LE1RF_1LA0RC_0RE1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5095_01 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LE1LB_0LG0LE_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RE1RB_0RG0RE_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5095_02 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LE1LB_0LG0LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RE1RB_0RG0RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5095_03 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LE1LB_1LG0LE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RE1RB_1RG0RE_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5095_04 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LE1LB_1LG0LG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RE1RB_1RG0RG_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5095_05 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LF1LB_1LG0LE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RF1RB_1RG0RE_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5095_06 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LF1LB_1LG0LG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RF1RB_1RG0RG_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5095_07 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1LE0RA_1LB0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_1RE0LA_1RB0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5095_08 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1LE0RA_1LB0LD_1LG1RF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_1RE0LA_1RB0RD_1RG1LF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5095_09 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1RE1RC_1LB0RA_1LC0LG_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5095_10 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1RE1RC_1LB0RA_1LC0LG_0LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_5095_11 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LA_1LE0RA_1LB1LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RA_1RE0LA_1RB1RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5095_12 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RD_0RE1RA_1LA---_0LG1LF_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5095_13 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RD_0RE1RA_1LA---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5095_14 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RD_0RE1RA_1LF---_0LG1LF_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
