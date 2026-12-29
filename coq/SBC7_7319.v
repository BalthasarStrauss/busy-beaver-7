(* SBC7_7319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_7319_00 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RF0LD_0LE---_1RD1LA_0RG0LF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LF0RD_0RE---_1LD1RA_0LG0RF_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7319_01 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RG0LD_1LE0LD_0LF0LG_1RA0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LG0RD_1RE0RD_0RF0RG_1LA0LE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7319_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LA1RD_---0RE_0RB0RF_1LB1RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7319_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LA1RD_---0RE_1LC0RF_0RC1RA_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7319_04 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LA1RD_---1RE_0LF0LB_1LB1RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7319_05 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LA1RD_---1RE_0RF0LB_1LB1RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7319_06 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LE0RD_---1LC_1LF0LE_0LG0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RE0LD_---1RC_1RF0RE_0RG0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7319_07 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0LB_0LA0LC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0RB_0RA0RC_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7319_08 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0LB_0LA0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0RB_0RA0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7319_09 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0LB_0LA0LC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0RB_0RA0RC_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7319_10 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0LC_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0RC_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7319_11 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0LC_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0RC_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7319_12 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0LC_0LA0LE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0RC_0RA0RE_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7319_13 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0RB_0LA0LC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0LB_0RA0RC_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7319_14 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1RD_---0RE_0RB0RB_0LA0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1LD_---0LE_0LB0LB_0RA0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
