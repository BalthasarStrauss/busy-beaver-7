(* SBC7_2443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2443_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RA_1LF0LE_1LC0LF_1LA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LA_1RF0RE_1RC0RF_1RA0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2443_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RA_1LF1LE_1RG0RA_1LB1RC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2443_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RA_1LF1LE_1RG0RA_1LB1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2443_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RA_1RE1LC_0RF0LF_---1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LA_1LE1RC_0LF0RF_---1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_2443_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LE1LC_1RC0LF_1LG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LB_1RE1RC_1LC0RF_1RG0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_2443_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LE1LC_1RC0LF_1LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LB_1RE1RC_1LC0RF_1RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_2443_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_0RG0RA_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_2443_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_0RG0RA_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_2443_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_0RG0RA_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_2443_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_1LA0RG_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_2443_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_1LA0RG_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2443_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RE_1LA0LD_1RF---_1LA0RG_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2443_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LE0LD_0LA0LG_1RB0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RE0RD_0RA0RG_1LB0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2443_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LE0LD_0LA0LG_1RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RE0RD_0RA0RG_1LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2443_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RF_1LE0LD_0LA0LG_1RB1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0LF_1RE0RD_0RA0RG_1LB1RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
