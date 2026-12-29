(* SBC7_2123.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2123) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2123_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LG0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RG0RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2123_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LG0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RG0RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2123_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_0LG1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_0RG1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2123_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LF_1RB1RE_1LG0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RF_1LB1LE_1RG0RA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_0LF1RA_0RA---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_0RF1LA_0LA---_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_0LF1RA_0RA---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_0RF1LA_0LA---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2123_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_0LF1RA_0RA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_0RF1LA_0LA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_0LF1RA_0RA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_0RF1LA_0LA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_0LF1RA_0RA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_0RF1LA_0LA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_1LF1RA_1RD---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_1RF1LA_1LD---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2123_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LE0LG_1RB0RF_1RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RE0RG_1LB0LF_1LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
