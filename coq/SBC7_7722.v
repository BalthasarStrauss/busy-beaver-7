(* SBC7_7722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_7722_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LB_0RC0LG_1RG0RF_---1RB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RB_0LC0RG_1LG0LF_---1LB_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7722_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LA_0RF1RG_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RA_0LF1LG_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7722_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1RE_---0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1LE_---0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7722_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1RE_---0RG_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1LE_---0LG_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7722_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LG_1RB1RE_---0LD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RG_1LB1LE_---0RD_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7722_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0RC_0RF1RG_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0LC_0LF1LG_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7722_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LE0LB_1RF0LC_0RG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RE0RB_1LF0RC_0LG0LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7722_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LE0LG_1RF0LC_0RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RE0RG_1LF0RC_0LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7722_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_0LF1RE_0RA1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_0RF1LE_0LA1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7722_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RB1RF_1RB1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LB1LF_1LB1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7722_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LB0LC_1RF1RE_1LA0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RB0RC_1LF1LE_1RA0LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7722_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LE0LB_1RF0LC_0RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RE0RB_1LF0RC_0LB0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7722_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_0LE0LB_1RF0LC_0RC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_0RE0RB_1LF0RC_0LC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7722_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_1LB0LC_0RF1RE_1LF1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RG_1RB0RC_0LF1LE_1RF1RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7722_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_1RE1LD_0RF1RB_1RA---_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
