(* SBC7_11780.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11780) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LF_1LB0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0RF_1RB0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LF_1LB0RA_1LC1RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0RF_1RB0LA_1RC1LG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LG_1LB0RA_1LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0RG_1RB0LA_1RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LG_1LB0RA_1LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0RG_1RB0LA_1RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LG_1LB0RA_1LC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0RG_1RB0LA_1RC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11780_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0RA_1LB0RA_1LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0LA_1RB0LA_1RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11780_06 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0RA_1LB0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0LA_1RB0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB1LG_1LB0RA_1LC0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB1RG_1RB0LA_1RC0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB1LG_1LB0RA_1LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB1RG_1RB0LA_1RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_09 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB1LG_1LB0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB1RG_1RB0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11780_10 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB1LG_1LB0RA_1LC1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB1RG_1RB0LA_1RC1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11780_11 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB1RB_1LB0RA_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB1LB_1RB0LA_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11780_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_1LB1LE_0RB0RA_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_1RB1RE_0LB0LA_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_11780_13 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD0LB_0RA0LA_0RD0RF_0RF0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD0RB_0LA0RA_0LD0LF_0LF0RC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_11780_14 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LB_0LD0LF_---0RD_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RC_1LA0RB_0RD0RF_---0LD_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
