(* SBC7_2458.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2458) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_2458_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE0LA_1LF0RG_0RC0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_2458_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE0LA_1LF0RG_0RC1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2458_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE0LA_1RF1LF_0LC0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2458_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE1RE_1LA1LF_---1LC_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_0RE1LE_1RA1RF_---1RC_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_2458_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_---0LC_1LG0RG_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2458_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_---0LF_1LG1RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_0RF0RE_---0RF_1RG1LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_2458_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_0RC0LC_1LE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2458_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LA0LC_0RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_2458_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LB0LC_1LE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2458_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LD0LC_0RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2458_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LD0LE_0RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2458_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LE0LC_0RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2458_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RE0LE_---0LF_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_0LE0RE_---0RF_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2458_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RE0LE_0LA0LF_1LE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_0LE0RE_0RA0RF_1RE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2458_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RE1LC_0LA0LF_1LE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_0LE1RC_0RA0RF_1RE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
