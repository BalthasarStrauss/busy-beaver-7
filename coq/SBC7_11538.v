(* SBC7_11538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11538_00 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LD_1RA0LD_0RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11538_01 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LD_1RA0LF_1RD0RG_1RA0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_11538_02 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF0RD_1LE0RG_1LC1RC_0RA0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LF0LD_1RE0LG_1RC1LC_0LA0RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_11538_03 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF0RD_1LE1RG_1LC1RC_0RA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LF0LD_1RE1LG_1RC1LC_0LA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_11538_04 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF0RD_1LE1RG_1LC1RC_1LD0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LF0LD_1RE1LG_1RC1LC_1RD0RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11538_05 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF1LD_1RA0LF_1RD0RG_1RA0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11538_06 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF1RD_1LA---_0RG0LB_0RA0LG_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_11538_07 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1LB_1RD1RA_0RA0RF_0LE0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_11538_08 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1LB_1RD1RA_0RA0RF_1LB0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_11538_09 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1LB_1RD1RA_0RA0RF_1RB0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11538_10 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1RD_0LE0LB_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11538_11 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11538_12 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1RD_0LE0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11538_13 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1RD_0LE0RC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11538_14 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LE0LD_1LC1RD_0RF0RG_1RA0RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
