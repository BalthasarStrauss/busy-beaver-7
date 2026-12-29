(* SBC7_7166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7166_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0RB_1RE0LE_1LD1RF_1LA---_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_01 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE0LE_0LF0RC_1LG0RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE0RE_0RF0LC_1RG0LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_02 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE0LE_0LF0RC_1LG0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE0RE_0RF0LC_1RG0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_03 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE0LE_0LF0RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE0RE_0RF0LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_04 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE0LE_0LF1RC_1LG0RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE0RE_0RF1LC_1RG0LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_05 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE0LE_0LF1RC_1LG0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE0RE_0RF1LC_1RG0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_7166_07 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1LG0LE_1LB1LF_0LD0RA_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1RG0RE_1RB1RF_0RD0LA_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_08 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1RD0LE_0LF1RC_1LG0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1LD0RE_0RF1LC_1RG0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_7166_09 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_1RD0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_1LD0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7166_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LE_0LC1RD_0LF1LC_1RG---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_7166_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LB_---0LE_1RF0LF_1LE1LC_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1RB_---0RE_1LF0RF_1RE1RC_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=01 *)
Lemma sbc7_7166_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LB_---0LE_1RF0LF_1LE1LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD1RB_---0RE_1LF0RF_1RE1RC_1RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7166_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7166_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LE_0LC0LE_0LF1LC_1RG---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.
