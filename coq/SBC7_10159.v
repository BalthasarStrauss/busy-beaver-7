(* SBC7_10159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10159_00 : ~halts (TM_from_str "1RB1LG_0LC1LC_0LA1RD_0RE0LF_1LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0RA1LD_0LE0RF_1RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10159_01 : ~halts (TM_from_str "1RB1LG_0LC1LC_0RE0LD_1RC0LF_0LF1RE_1LA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0LE0RD_1LC0RF_0RF1LE_1RA0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_02 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LA1RD_0RE0LF_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_03 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10159_04 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_05 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_06 : ~halts (TM_from_str "1RB1LG_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_07 : ~halts (TM_from_str "1RB1LG_0LC1LD_0RF1RD_0RE0LF_1LF0RB_0LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0LF1LD_0LE0RF_1RF0LB_0RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_08 : ~halts (TM_from_str "1RB1LG_0LC1LD_0RF1RD_0RE0LF_1LF0RB_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_0LF1LD_0LE0RF_1RF0LB_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10159_09 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA0LB_1LA1RE_---0RF_0RG0RD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA0RB_1RA1LE_---0LF_0LG0LD_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_10159_10 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA0LB_1LA1RE_---0RF_0RG1LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA0RB_1RA1LE_---0LF_0LG1RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_11 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1RD_0RE0LF_0LF0RG_1RG1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_12 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RB1RD_0RE0LF_1LF0RB_0LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LB1LD_0LE0RF_1RF0LB_0RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_13 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RB1RD_0RE0LF_1LF0RB_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LB1LD_0LE0RF_1RF0LB_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10159_14 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
