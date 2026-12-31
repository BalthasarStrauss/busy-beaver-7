(* SBC7_8472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8472_00 : ~halts (TM_from_str "1RB1LE_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8472_01 : ~halts (TM_from_str "1RB1LE_0LC1LD_1RE1LA_0RG0LC_0RF---_1LB1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8472_02 : ~halts (TM_from_str "1RB1LE_0LC1LE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_03 : ~halts (TM_from_str "1RB1LE_0LC1LF_0LA1RD_0RE0LB_1LC0RC_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_0RA1LD_0LE0RB_1RC0LC_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_04 : ~halts (TM_from_str "1RB1LE_0LC1LF_0LA1RD_0RE0LB_1LC0RC_0RG---_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_0RA1LD_0LE0RB_1RC0LC_0LG---_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_05 : ~halts (TM_from_str "1RB1LE_0LC1LF_0LA1RD_0RE0LB_1LC0RC_0RG---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_0RA1LD_0LE0RB_1RC0LC_0LG---_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8472_06 : ~halts (TM_from_str "1RB1LE_0LC1LF_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_07 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RB1RD_0RE0LG_1LC0RF_0LA1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_0LB1LD_0LE0RG_1RC0LF_0RA1RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8472_08 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RE0LD_0LE0RC_1LA0RG_---1LC_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LE0RD_0RE0LC_1RA0LG_---1RC_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_09 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_0LF0LF_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_0RF0RF_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_10 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_0LF0RA_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_0RF0LA_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_11 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_0LF0RC_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_0RF0LC_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_12 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_0LF0RG_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_0RF0LG_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8472_13 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RF1RD_0LA---_0LF1LB_0RG0LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_1LF1LD_0RA---_0RF1RB_0LG0RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_8472_14 : ~halts (TM_from_str "1RB1LE_0LC1LG_0LA1RD_0RE0RF_1LC0RC_0LB1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_0RA1LD_0LE0LF_1RC0LC_0RB1RF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.
