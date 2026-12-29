(* SBC7_7048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RA_1LC0LF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LA_1RC0RF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RA_1LC0LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LA_1RC0RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RA_1LC0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LA_1RC0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7048_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RA_1LC0LF_0LG1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LA_1RC0RF_0RG1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7048_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RA_1LC0LF_0LG1RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LA_1RC0RF_0RG1LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RF_1LC0LF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LF_1RC0RF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RF_1LC0LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LF_1RC0RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE0RF_1LF0LG_0LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE0LF_1RF0RG_0RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7048_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1LA_1LB0LF_0LG0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE1RA_1RB0RF_0RG0LE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1LA_1LF0LG_0LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE1RA_1RF0RG_0RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7048_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1LC_1LF0LG_0LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE1RC_1RF0RG_0RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1LF_0LF0LG_0RA---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE1RF_0RF0RG_0LA---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7048_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RA0LD_1LE1LF_0RD0LG_0RA---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LA0RD_1RE1RF_0LD0RG_0LA---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
