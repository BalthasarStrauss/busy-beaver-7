(* SBC7_11747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010101 d1a=01 *)
Lemma sbc7_11747_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LB_1RE0LG_1RC---_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RB_1LE0RG_1LC---_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010101 d1a=01 *)
Lemma sbc7_11747_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LB_1RE0LG_1RC---_0RA1RB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RB_1LE0RG_1LC---_0LA1LB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11747_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LC_1LE0LC_0LF0LB_0RA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RC_1RE0RC_0RF0RB_0LA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_11747_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LC_1LE0LC_0LF0LB_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RC_1RE0RC_0RF0RB_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11747_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD0LC_1LE0LC_0LF0LB_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD0RC_1RE0RC_0RF0RB_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11747_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LG0LD_1LE1LB_1RA0LD_0RE1LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11747_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11747_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_1LE0LB_1RB1RG_1RA0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11747_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_1LE0LB_1RB1RG_1RA0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11747_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_1LE0LB_1RB1RG_1RA1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11747_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RF0LD_0LE1LE_1RA0RF_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11747_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RF0LD_0LE1LE_1RA0RF_1RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11747_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RF0LD_0LE1LE_1RA0RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11747_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RF0LD_1LE1LC_1RB1RG_1RA0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11747_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RG0LD_1LE0LB_1RB---_1RA0LB_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
