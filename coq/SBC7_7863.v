(* SBC7_7863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7863_00 : ~halts (TM_from_str "1RB1LD_0LC0RD_0LA1RD_0RE1LF_1LC1RA_0RF0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7863_01 : ~halts (TM_from_str "1RB1LD_0LC0RD_0RD1LC_1LF1RE_0RC1LB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_0LD1RC_1RF1LE_0LC1RB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7863_02 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0LE0RC_0RF0LG_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_0RE0LC_0LF0RG_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7863_03 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0RE0LG_1RF0LB_0RB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7863_04 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0RE0RB_1RF0LB_0RG0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7863_05 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0RE0RB_1RF0LB_1LA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7863_06 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_0RE0RB_1RF0LG_0RG0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7863_07 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0RC_1LE0RC_0LA1RF_---0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0LC_1RE0LC_0RA1LF_---0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_7863_08 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RA1LD_1LE1RF_0LC0RG_0RE0RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7863_09 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7863_10 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7863_11 : ~halts (TM_from_str "1RB1LD_0LC0RE_---1RD_1LA0LB_1RB1RF_0LD0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7863_12 : ~halts (TM_from_str "1RB1LD_0LC0RE_---1RD_1LA0LD_1RB1RF_0LD0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7863_13 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LA1RD_1LB0LB_---1RF_0RG1RC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LE_0RA1LD_1RB0RB_---1LF_0LG1LC_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7863_14 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB---_0RF0LF_1RG0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
