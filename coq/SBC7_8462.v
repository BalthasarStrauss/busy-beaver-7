(* SBC7_8462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1LB_1RE1RF_1LA0LE_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1LD_1RE1RF_1LA0LE_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_02 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1RC_1RE1RF_1LA0LE_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD1RD_1RE1RF_1LA0LE_---0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_04 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RF0LD_1RE1LA_1RC0RG_0LD---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8462_05 : ~halts (TM_from_str "1RB1LE_0LC0RE_---0RD_1LE1RF_0LF0RG_1RG0LA_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_06 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LF0RD_1LA0RD_1LF0RD_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RF0LD_1RA0LD_1RF0LD_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_07 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LF0RD_1LA0RF_1LF0RD_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RF0LD_1RA0LF_1RF0LD_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8462_08 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LF0RD_1LA1RB_1LF0RD_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RF0LD_1RA1LB_1RF0LD_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_09 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LF1RD_0RE1LB_1LF1RD_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RF1LD_0LE1RB_1RF1LD_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8462_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LF1RD_0RE1LB_1LF1RD_0LA0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RF1LD_0LE1RB_1RF1LD_0RA0LG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8462_11 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LG1LD_0RB---_1RF1LB_1LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RG1RD_0LB---_1LF1RB_1RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8462_12 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RD1LB_0RE1LD_1LF1RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0LD1RB_0LE1RD_1RF1LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8462_13 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RD1LB_0RE1RC_1LF1LC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0LD1RB_0LE1LC_1RF1RC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8462_14 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RD1LB_0RE1RC_1LF1RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0LD1RB_0LE1LC_1RF1LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
