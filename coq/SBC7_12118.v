(* SBC7_12118.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12118) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12118_00 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RG_1RA0RE_0RC0LF_1LB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12118_01 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD---_1LE0RG_0LG0RA_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12118_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD1RF_0LE1LD_1RB1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_12118_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD---_1LG1LE_1RD0RA_0RE0LA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD---_1RG1RE_1LD0LA_0LE0RA_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_12118_04 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD---_1LG1LE_1RD0RA_0RE0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD---_1RG1RE_1LD0LA_0LE0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_12118_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD---_1LG1LE_1RD0RA_0RE0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD---_1RG1RE_1LD0LA_0LE0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_12118_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD---_1LG1LE_1RD0RA_1LA0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD---_1RG1RE_1LD0LA_1RA0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12118_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0LA_1LG1LE_1RD0RA_0RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD0RA_1RG1RE_1LD0LA_0LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12118_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0LG_1RF1LE_1LF0RA_0RB1LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD0RG_1LF1RE_1RF0LA_0LB1RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12118_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LF1RE_1LF1RA_1RE0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_12118_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LG0LE_1LB1LE_0RB---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD0LA_1RG0RE_1RB1RE_0LB---_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_12118_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LG0LE_1LB1LE_0RB---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD0LA_1RG0RE_1RB1RE_0LB---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12118_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RE_1LB1RD_1RF---_0RG0LA_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12118_13 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RE_1LB1RD_1RF---_1LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12118_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RE_1LB1RD_1RF---_1LA0RG_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
