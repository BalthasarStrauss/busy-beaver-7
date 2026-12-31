(* SBC7_11722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11722_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LC_0RG0RF_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RC_0LG0LF_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_11722_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1RE1LF_1LG0LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1LE1RF_1RG0RB_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11722_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0LC_0LB0LF_1LG---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0RC_0RB0RF_1RG---_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11722_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0LD_0LB0LF_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0RD_0RB0RF_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11722_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0LD_0LB0LF_1LG---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0RD_0RB0RF_1RG---_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11722_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0LG_0LB0LF_1LD1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0RG_0RB0RF_1RD1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_11722_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RE_0RF0LG_0LB1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0LE_0LF0RG_0RB1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11722_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RF_0LB0LF_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0LF_0RB0RF_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11722_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RG_0LB0LF_1LD---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0LG_0RB0RF_1RD---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11722_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RG_0LB0LF_1LD1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE0LG_0RB0RF_1RD1LB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11722_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LD_0LB0LF_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RD_0RB0RF_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11722_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LD_0LB1LF_1RC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RD_0RB1RF_1LC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11722_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LG_0LB0LF_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RG_0RB0RF_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11722_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RC_0LB0LF_1LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LC_0RB0RF_1RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11722_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RC_0LB0LF_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LC_0RB0RF_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
