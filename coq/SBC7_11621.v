(* SBC7_11621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11621_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RE_0LA---_0LF1RB_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LE_0RA---_0RF1LB_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11621_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RF_0LA1LF_0LD1LG_1RB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LF_0RA1RF_0RD1RG_1LB0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_0LE1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_0RE1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_0RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_0LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LC1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RC1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LC1LG_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RC1RG_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LC1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RC1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LC1LG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RC1RG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LC1LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RC1RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LF1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RF1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LG1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RG1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1RE1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1LE1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11621_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1RG1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1LG1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
