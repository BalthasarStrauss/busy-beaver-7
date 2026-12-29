(* SBC7_1608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1608_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE1LD_0RA0LF_1RA1LE_1RD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE1RD_0LA0RF_1LA1RE_1LD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1608_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1LA0RF_1RD---_1RG0LD_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1608_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0LD_1LA---_1RF0LB_0RB0RF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1608_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0LD_1LA---_1RF1LG_0RB0RF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1608_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0LD_1LA0RA_1RF0LB_0RB1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1608_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0LD_1LA0RA_1RF1RC_0RB1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1608_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0RD_---0RE_1RF1RC_0RB0RA_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1608_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RA0LD_1LA0RA_1RF0RG_0LE1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1608_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RB0LD_1LA1RG_0LF1RE_1LD0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LB0RD_1RA1LG_0RF1LE_1RD0LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1608_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1LA0RF_0LF1RG_1RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1608_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1LA0RF_1RD---_1RG0LD_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1608_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1LA0RF_1RD---_1RG0RE_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1608_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC0LD_1LA0RF_1RD---_1RG0RG_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_1608_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_0LF1RF_0RG0LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_0RF1LF_0LG0RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1608_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA1RG_1RB1LF_0LD0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA1LG_1LB1RF_0RD0LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
