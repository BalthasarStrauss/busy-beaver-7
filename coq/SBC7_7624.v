(* SBC7_7624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7624_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RD_0LA1RE_0LF0LB_0LD1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LD_0RA1LE_0RF0RB_0RD1RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_7624_01 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA0LF_0LA1RB_1LA---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA0RF_0RA1LB_1RA---_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_7624_02 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA0LF_0LA1RB_1LA---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA0RF_0RA1LB_1RA---_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_03 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LA_0LF0RD_0RD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RA_0RF0LD_0LD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_04 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LA_0LF1RB_0RD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RA_0RF1LB_0LD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_05 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LA_0LF1RB_1RB0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RA_0RF1LB_1LB0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_06 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LF_0LA0RD_0RB---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RF_0RA0LD_0LB---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_07 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LF_0LA1RB_0RB---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RF_0RA1LB_0LB---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_08 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LF_0LA1RB_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RF_0RA1LB_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1011 d1a=01 *)
Lemma sbc7_7624_09 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LF_0LA1RB_1LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RF_0RA1LB_1RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7624_10 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LF_0LF1RB_1RB0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RF_0RF1LB_1LB0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1111 d1=1101 d1a=- *)
Lemma sbc7_7624_11 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1LF_1RC1RB_1LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1RF_1LC1LB_1RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7624_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RE_0LF1LB_0RD---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LE_0RF1RB_0LD---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7624_13 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RF_0LA0RD_---1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LF_0RA0LD_---1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7624_14 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA1RF_0LA0RE_---1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA1LF_0RA0LE_---1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
