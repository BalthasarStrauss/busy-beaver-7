(* SBC7_1764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1764_00 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LE_1RB0LD_0RF---_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_01 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LA0LB_1RF0RE_1LA0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RF_1RA0RB_1LF0LE_1RA0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_02 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LA0LB_1RF0RE_1LA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RF_1RA0RB_1LF0LE_1RA0RG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_03 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LA0LB_1RF0RE_1LA1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RF_1RA0RB_1LF0LE_1RA1RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_04 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LA0LB_1RF0RE_1LA1LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RF_1RA0RB_1LF0LE_1RA1RG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_1764_05 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1RB1RG_1LF---_1RD0LA_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_06 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LF_1RD0RE_0LA0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RF_1LD0LE_0RA0LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_07 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LF_1RD0RE_0LA0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RF_1LD0LE_0RA0LD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1764_08 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LF_1RD0RE_0LA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RF_1LD0LE_0RA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1764_09 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1RC_1RB0LD_0RF---_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_1764_10 : ~halts (TM_from_str "1RB0LC_0LA0RE_1RD1LG_0RE0LB_0RF0LF_1LB1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1LD1RG_0LE0RB_0LF0RF_1RB1LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1764_11 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD---_0RE1LF_1LA0LA_1LG0RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD---_0LE1RF_1RA0RA_1RG0LG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1764_12 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD---_1LE1RB_1RB1LG_0RG0RD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD---_1RE1LB_1LB1RG_0LG0LD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1764_13 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD0RG_0RE1LF_1LA0RE_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD0LG_0LE1RF_1RA0LE_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1764_14 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD0RG_1RE1LF_0RF1LB_1LC1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD0LG_1LE1RF_0LF1RB_1RC1LE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
