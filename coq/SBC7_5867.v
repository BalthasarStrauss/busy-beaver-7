(* SBC7_5867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_00 : ~halts (TM_from_str "1RB0RE_0RC1LA_1RD1RA_0LA1RG_0LF0RB_1LD---_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_01 : ~halts (TM_from_str "1RB0RE_0RC1LA_1RD1RA_0LA1RG_0LF0RB_1LD---_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_02 : ~halts (TM_from_str "1RB0RE_0RC1LA_1RD1RA_0LA1RG_0LF0RB_1LD---_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5867_03 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LA0RD_1RF0LE_0RF1RA_0LG1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5867_04 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LB_1LE---_1RG1RF_0LC1RF_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5867_05 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LB_1RA0LG_1LF1RB_1LC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0RB_1LA0RG_1RF1LB_1RC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_5867_06 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LE_1LA0RF_1RG0LF_0LD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0RE_1RA0LF_1LG0RF_0RD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_5867_07 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0LE_1LA1LA_1RG0LF_0LD0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0RE_1RA1RA_1LG0RF_0RD0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;1] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_08 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RG_1RA0RG_1LF1RB_0LB---_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_09 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RG_1RA1RB_1LF1RB_0LB---_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5867_10 : ~halts (TM_from_str "1RB0RE_0RC1LC_1RD0LE_0LA1RB_1LF0RB_0LG0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5867_11 : ~halts (TM_from_str "1RB0RE_0RC1LC_1RD0LE_1LC0RG_0RF1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5867_12 : ~halts (TM_from_str "1RB0RE_0RC1LC_1RD0LE_1LC0RG_0RF1RB_0LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_13 : ~halts (TM_from_str "1RB0RE_0RC1LC_1RD1RF_0RE0LF_1LA---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5867_14 : ~halts (TM_from_str "1RB0RE_0RC1LC_1RD1RF_1RE0LF_1LC---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
