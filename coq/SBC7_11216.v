(* SBC7_11216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11216_00 : ~halts (TM_from_str "1RB1RD_0LC0LD_1RG1LA_0RF1LE_1RF1LA_---0RC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11216_01 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LD1RC_1RF1LE_0LC0LG_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11216_02 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LD1RC_1RF1LE_0LC1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11216_03 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LF1LD_1RE0LB_0RG1LD_1RD---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11216_04 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LF1LD_1RE0LB_0RG1RB_1RD---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11216_05 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LG0RD_1RE0RD_0LF0RA_1LB1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_0RG0LD_1LE0LD_0RF0LA_1RB1RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11216_06 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LG0RD_1RE0RD_0LF0RA_1LB1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_0RG0LD_1LE0LD_0RF0LA_1RB1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11216_07 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LG0RD_1RE1RB_0LF0RA_1LB1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_0RG0LD_1LE1LB_0RF0LA_1RB1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11216_08 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LG1LD_1RE0LB_0RF0LB_1RA0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11216_09 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LG1LD_1RE0LB_0RF0LE_1RA0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11216_10 : ~halts (TM_from_str "1RB1RD_0LC0LE_0LG1LD_1RE0LB_0RF1LA_1RA0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11216_11 : ~halts (TM_from_str "1RB1RD_0LC0LE_0RD1RC_1LE1RA_0LA0RF_0RG0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11216_12 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE0RD_0LF0RA_1LB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE0LD_0RF0LA_1RB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11216_13 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE0RD_0LF0RA_1LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE0LD_0RF0LA_1RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11216_14 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LG0RD_1RE0RD_0LF0RA_1LB1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RE_1RG0LD_1LE0LD_0RF0LA_1RB1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
