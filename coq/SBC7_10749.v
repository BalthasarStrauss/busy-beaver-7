(* SBC7_10749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10749_00 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RF_1RF1RE_1LC1RG_0RE0LE_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10749_01 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RG_1RA0LE_0LF1LE_1RD1RF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10749_02 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RG_1RE1LC_0RF0LC_1RA1RD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10749_03 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1LD_1LE0LD_0RF0LC_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10749_04 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1LD_1RE0LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_05 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1LF_1RF1LE_0LF0LF_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1RF_1LF1RE_0RF0RF_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_06 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1LF_1RF1LE_0LF0RA_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1RF_1LF1RE_0RF0LA_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_07 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1LF_1RF1LE_0LF0RD_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1RF_1LF1RE_0RF0LD_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_08 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1LF_1RF1LE_0LF1LC_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1RF_1LF1RE_0RF1RC_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10749_09 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RD_0RG1LE_1LF0RC_1LG1LB_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LD_0LG1RE_1RF0LC_1RG1RB_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10749_10 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RE_1LC0LE_1RF1LB_0RG0RD_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_11 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RF_1RF1LE_0LF0LF_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LF_1LF1RE_0RF0RF_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_12 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RF_1RF1LE_0LF0RD_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LF_1LF1RE_0RF0LD_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_13 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RF_1RF1LE_0LF1LC_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LF_1LF1RE_0RF1RC_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10749_14 : ~halts (TM_from_str "1RB1RC_0LA---_0LD1RG_1RF1LE_1LC0RC_0RE0LB_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RD1LG_1LF1RE_1RC0LC_0LE0RB_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
