(* SBC7_4847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4847_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LB_1LE1RG_1RA0LG_1LA1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4847_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LB_1LE1RG_1RA0LG_1LB1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4847_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LB_1LF1RB_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RB_1RF1LB_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4847_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LF_0LF0LG_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RF_0RF0RG_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LF_1RB0LG_0RA0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RF_1LB0RG_0LA0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LF_1RB0LG_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RF_1LB0RG_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_0LF0LA_0RA0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_0RF0RA_0LA0RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_0LF0LA_0RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_0RF0RA_0LA0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_0LF0LA_0RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_0RF0RA_0LA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4847_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_0LF0LF_0RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_0RF0RF_0LA0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4847_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_0LF0LF_0RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_0RF0RF_0LA0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4847_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1LE1LG_1RB1LE_0RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0RD0RC_1RE1RG_1LB1RE_0LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
