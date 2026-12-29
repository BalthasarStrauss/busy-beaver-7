(* SBC7_4849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF0LG_0RA0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF0RG_0LA0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4849_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF0LG_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF0RG_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4849_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF1LG_0RA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF1RG_0LA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4849_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF1LG_0RA0LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF1RG_0LA0RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF1LG_0RA0LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF1RG_0LA0RB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4849_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_0LF1LG_0RA0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_0RF1RG_0LA0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_1RB0LG_0RA0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_1LB0RG_0LA0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4849_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_1RB0LG_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_1LB0RG_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4849_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_1RB1LG_0RA0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_1LB1RG_0LA0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0LF0LA_0RA0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0RF0RA_0LA0RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0LF0LA_0RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0RF0RA_0LA0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4849_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0LF0LA_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0RF0RA_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0LF0LB_0RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0RF0RB_0LA0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0LF0LF_0RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0RF0RF_0LA0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4849_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LG_0LF0LF_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RG_0RF0RF_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
