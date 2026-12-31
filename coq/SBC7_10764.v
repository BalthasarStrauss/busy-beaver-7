(* SBC7_10764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10764_00 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0RG_1LE1RA_1RF1LE_1RA1LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10764_01 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0RG_1RE1RA_1LF1LE_1RD1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10764_02 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1LE_1LE1RA_0LF0RG_0RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10764_03 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1LE_1LE1RA_0LF0RG_1RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10764_04 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1LE_1LE1RA_0LF0RG_1RC0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10764_05 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1LF_1LE1RA_0RC0RE_0LG---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10764_06 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1LF_1LE1RA_0RC0RE_0LG---_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10764_07 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1LF_1LE1RA_0RC0RE_0LG---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10764_08 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1RE_1LE1RA_0LF0RG_1RC0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10764_09 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LC0RD_---1RE_1LF0RA_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1RC0LD_---1LE_1RF0LA_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10764_10 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD0RA_---1LE_1LF0RF_1RC1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1RD0LA_---1RE_1RF0LF_1LC1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10764_11 : ~halts (TM_from_str "1RB1RC_0LA0LE_1LD0RA_0RC1LE_1LF1RF_1LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1RD0LA_0LC1RE_1RF1LF_1RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10764_12 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0RB_1LB0RC_1LF1LD_---0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0LB_1RB0LC_1RF1RD_---0RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10764_13 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0RB_1LB0RC_1LG1LF_0RD---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0LB_1RB0LC_1RG1RF_0LD---_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10764_14 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0RC_1LB0RC_1LF1LD_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0LC_1RB0LC_1RF1RD_0LE0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
