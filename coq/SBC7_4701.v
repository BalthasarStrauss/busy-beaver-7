(* SBC7_4701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4701_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LD_1LE0RA_0RF0LF_0LC1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD0RD_1RE0LA_0LF0RF_0RC1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LF_0LC0RD_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RF_0RC0LD_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4701_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LF_1LC0RD_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RF_1RC0LD_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LG_0RA0RF_---0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RG_0LA0LF_---0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LG_0RA0RF_---1LE_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RG_0LA0LF_---1RE_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LG_0RA1LF_---0LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RG_0LA1RF_---0RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LG_0RA1LF_---0LE_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RG_0LA1RF_---0RE_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LG_0RA1RF_---1LA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RG_0LA1LF_---1RA_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB1LG_0RA1RF_---1LB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LE0RD_1RB1RG_0LA1LF_---1RB_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0001 d1a=01 *)
Lemma sbc7_4701_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE---_1LF0LG_0RB0RA_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4701_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE---_1LF0LG_1LB0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LF0RD_1RE---_1RF0RG_1RB0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_4701_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE---_1LF1LG_1LB0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LF0RD_1RE---_1RF1RG_1RB0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;0;1] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;0;0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE1LB_0RD0LF_0LC0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LF0RD_1RE1RB_0LD0RF_0RC0LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE1LB_1LC0LF_0LC0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LF0RD_1RE1RB_1RC0RF_0RC0LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4701_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1LE1LB_1LC0LF_0LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LF0RD_1RE1RB_1RC0RF_0RC0LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
