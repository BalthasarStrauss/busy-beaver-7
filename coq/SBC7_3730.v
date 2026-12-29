(* SBC7_3730.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3730) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RE_1LE1RC_0LB1RG_1LE0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LE_1RE1LC_0RB1LG_1RE0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE0RE_0LB1LC_0LC1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE0LE_0RB1RC_0RC1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE0RE_0LB1LC_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE0LE_0RB1RC_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE0RE_0LB1RC_0LC1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE0LE_0RB1LC_0RC1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE0RE_0LB1RC_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE0LE_0RB1LC_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3730_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE1RC_0LB0RB_0LC1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE1LC_0RB0LB_0RC1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE1RC_0LB0RB_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE1LC_0RB0LB_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3730_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LA_1RF1RE_---0LB_1LC0RG_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0RA_1LF1LE_---0RB_1RC0LG_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_---0LA_1RC0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_---0LA_1RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_---0LA_1RF0LB_1LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_---0LA_1RF0LE_1LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0LA_0RC0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0LA_0RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3730_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0LA_0RC1RD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
