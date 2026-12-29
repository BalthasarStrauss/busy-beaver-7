(* SBC7_1765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1765_00 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD1RG_0RE1LF_1LA0RC_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD1LG_0LE1RF_1RA0LC_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1765_01 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD1RG_0RE1LF_1LA0RE_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD1LG_0LE1RF_1RA0LE_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1765_02 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD1RG_1RE1LF_0RF1LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD1LG_1LE1RF_0LF1RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1765_03 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD1RG_1RE1LF_0RF1LB_1LC1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD1LG_1LE1RF_0LF1RB_1RC1LE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1765_04 : ~halts (TM_from_str "1RB0LC_0LA0RF_0RD0RB_0LE---_1LA0RG_1RE1LC_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1765_05 : ~halts (TM_from_str "1RB0LC_0LA0RF_0RD0RB_0LE---_1LA0RG_1RE1LC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1765_06 : ~halts (TM_from_str "1RB0LC_0LA0RF_0RD0RB_0LE---_1LA0RG_1RE1LC_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1765_07 : ~halts (TM_from_str "1RB0LC_0LA0RF_0RD0RB_0LE---_1LA0RG_1RE1LC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1765_08 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD---_1LE0LA_1LF0RD_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD---_1RE0RA_1RF0LD_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1765_09 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD---_1LE0LA_1LF1RD_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD---_1RE0RA_1RF1LD_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1765_10 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD---_1LE0LB_1LF0LG_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD---_1RE0RB_1RF0RG_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1765_11 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD---_1LE0LB_1LF1LF_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD---_1RE0RB_1RF1RF_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_1765_12 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LA_0RD1LE_1RA0RG_1RE1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1765_13 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LE_0RC0LB_1LA0LG_1RE0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD1RE_0LC0RB_1RA0RG_1LE0LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1765_14 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LE_0RC0LB_1LA1LG_1RE0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD1RE_0LC0RB_1RA1RG_1LE0LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
