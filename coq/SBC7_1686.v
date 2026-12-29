(* SBC7_1686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_00 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_01 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_02 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_03 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_04 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1686_06 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD1LA_1LE0LG_0LF0LF_0RA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD1RA_1RE0RG_0RF0RF_0LA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD1LE_0LE1RB_1RF0RG_1LA---_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_08 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD1LG_0LE1RB_1RF0LC_1LA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0LE_0LA0RB_0RC0RF_1RG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_10 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0LE_1RF0LA_0LA0RD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_11 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0LF_0LA0RB_0RC---_1RG0RF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1686_12 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0LF_0LA0RB_0RC---_1RG0RF_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_1686_13 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RE_---0LA_1RF0LG_1RA1RB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1686_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0RC0LB_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
