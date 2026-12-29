(* SBC7_3080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3080_00 : ~halts (TM_from_str "1RB0LE_0LB1LC_1LD1RE_1LA---_0LG0RF_1RE0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_1RD1LE_1RA---_0RG0LF_1LE0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3080_01 : ~halts (TM_from_str "1RB0LE_0LB1LC_1LD1RE_1LA0RG_0LD0RF_1RE0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_1RD1LE_1RA0LG_0RD0LF_1LE0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3080_02 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RB1RD_---0RE_1LF1RG_1LA0LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_1LB1LD_---0LE_1RF1LG_1RA0RF_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3080_03 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1LF_0RF0LA_0LC---_1LG0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_1LD1RF_0LF0RA_0RC---_1RG0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3080_04 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1LF_0RF0LA_0LC0LG_1LE0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_1LD1RF_0LF0RA_0RC0RG_1RE0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3080_05 : ~halts (TM_from_str "1RB0LE_0LB1RC_0LD---_0RG1RE_0RF0LC_1LG1RD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3080_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_0LD0RG_1RG1LA_1LF0LC_1LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0RD0LG_1LG1RA_1RF0RC_1RC0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3080_07 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE0RG_0LF0LA_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE0LG_0RF0RA_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3080_08 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RB_0LF0RA_1LA1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LB_0RF0LA_1RA1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_3080_09 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RG_1LF0RA_0LA1LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LG_1RF0LA_0RA1RF_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_3080_10 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RG_1LF0RA_0LA1LF_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LG_1RF0LA_0RA1RF_1RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_3080_11 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RG_1LF0RA_0LA1LF_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LG_1RF0LA_0RA1RF_1LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_3080_12 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RG_1LF1LC_0LA1LF_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LG_1RF1RC_0RA1RF_1RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_3080_13 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE1RG_1LF1RG_0LA1LF_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE1LG_1RF1LG_0RA1RF_1RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3080_14 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0LA_1LE0RE_0LF0LG_1RC1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
