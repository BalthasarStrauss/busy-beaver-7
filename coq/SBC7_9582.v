(* SBC7_9582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_0LF0RE_0LB1LF_0LA---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_0RF0LE_0RB1RF_0RA---_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9582_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_1LG0RE_0LB0LF_0RD---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_1RG0LE_0RB0RF_0LD---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_1RB0RE_0LB1LF_0LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_1LB0LE_0RB1RF_0RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_9582_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_0LF0LA_0RE0LD_0RB1RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9582_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RD_0RF0LA_0LC0RB_1RA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9582_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RD_0RF0LA_0LC0RB_1RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9582_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RD_0RF0LA_0LC1LD_1RA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9582_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RD_0RF0LA_0LC1RB_1RA0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_---0LA_0RC1RE_0LB1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_---0RA_0LC1LE_0RB1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_09 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RD0LA_0LB1LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LD0RA_0RB1RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RF0LA_0LB1LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LF0RA_0RB1RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1LE0LA_0LB1LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1RE0RA_0RB1RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9582_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RB0LA_0LA1RD_0RB0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=11 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9582_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RE0LA_0LB1LD_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LE0RA_0RB1RD_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9582_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_1RF0LA_0LB1LC_---1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_1LF0RA_0RB1RC_---1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
