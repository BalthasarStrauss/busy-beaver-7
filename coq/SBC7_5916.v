(* SBC7_5916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5916_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA1RG_1RB1LC_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA1LG_1LB1RC_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5916_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA1RG_1RF1LC_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA1LG_1LF1RC_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5916_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LA---_1RE1LF_0LG0LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA0RD_1RA---_1LE1RF_0RG0RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5916_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE1RG_1RB0LF_1LD1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA0RD_1RE1LG_1LB0RF_1RD1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5916_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RB0LD_1LE1LA_0LF0LG_1RA---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LB0RD_1RE1RA_0RF0RG_1LA---_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5916_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5916_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RC0LD_1LE0RG_1RB0LF_1LD0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LC0RD_1RE0LG_1LB0RF_1RD0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5916_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RC0LD_1LE0RG_1RB0LF_1LD0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LC0RD_1RE0LG_1LB0RF_1RD0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5916_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RC1LD_1LE---_1RF0LB_0RG0RG_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5916_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_1LA---_1RF1LF_0LG0RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_1RA---_1LF1RF_0RG0LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5916_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_1LE---_1RF0LG_0LG0RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_1RE---_1LF0RG_0RG0LA_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_5916_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE1LD_1LB0RG_---1RF_0RG1RA_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_5916_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE1LD_1LB0RG_---1RF_0RG1RA_0LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_5916_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE1LD_1LB0RG_---1RF_0RG1RA_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_5916_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE1LD_1LB0RG_---1RF_0RG1RA_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
