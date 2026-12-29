(* SBC7_7453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7453_00 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LF1RD_0RE1LE_0RC0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1RF1LD_0LE1RE_0LC0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7453_01 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LF1RD_0RE1LG_0RC0LF_0LG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1RF1LD_0LE1RG_0LC0RF_0RG---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_7453_02 : ~halts (TM_from_str "1RB1LC_0LC1LE_1RF1LD_1LE0RC_0LB---_0RG0LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1LF1RD_1RE0LC_0RB---_0LG0RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7453_03 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0LA_1LC1RA_0RE0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7453_04 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0LD_1LC1RA_0RE0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7453_05 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0RB_1LC1RA_---0RG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7453_06 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0RB_1LC1RA_0RE0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7453_07 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0RF_1LC1RA_0LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7453_08 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LA1RD_0RE0RG_1LC1RA_0RE0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7453_09 : ~halts (TM_from_str "1RB1LC_0LC1LF_0LF0LD_1RE---_0RF1LA_1RG0LE_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_0RF0RD_1LE---_0LF1RA_1LG0RE_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7453_10 : ~halts (TM_from_str "1RB1LC_0LC1LF_0RF0LD_0LE0RG_1LA1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_0LF0RD_0RE0LG_1RA1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7453_11 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LB_0LA0RF_0RE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RB_0RA0LF_0LE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7453_12 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0LG_0RB0RD_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0RG_0LB0LD_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7453_13 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC0RB_0LA1RF_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC0LB_0RA1LF_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7453_14 : ~halts (TM_from_str "1RB1LC_0LC1LF_1LE1RD_0RC1LE_0LA1RF_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RF_1RE1LD_0LC1RE_0RA1LF_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
