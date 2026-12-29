(* SBC7_7415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7415_00 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD1RE_1RE1LF_0RF---_1LB0RC_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0RD1LE_1LE1RF_0LF---_1RB0LC_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7415_01 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD1RE_1RE1LF_0RF0LB_1LB0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0RD1LE_1LE1RF_0LF0RB_1RB0LC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7415_02 : ~halts (TM_from_str "1RB1LC_0LA1RG_0RD0LG_1RE1LD_1LF0RC_0LB0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0LD0RG_1LE1RD_1RF0LC_0RB0RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7415_03 : ~halts (TM_from_str "1RB1LC_0LA1RG_0RD0LG_1RE1LD_1LF0RC_1RF0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0LD0RG_1LE1RD_1RF0LC_1LF0RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7415_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0LD_1RE1RB_0RC1RF_0RA0RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7415_05 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD0RD_0LE1RF_1RF1LB_0RC1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1RD0LD_0RE1LF_1LF1RB_0LC1LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7415_06 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RC1LD_0LG0LE_1RF---_0RB1LD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LC1RD_0RG0RE_1LF---_0LB1RD_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_07 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD---_1LC0RA_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_08 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD---_1LC0RA_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_09 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD---_1LC0RA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_10 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LA_0LB0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_11 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LA_1LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_12 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LA_1LC0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_13 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LA_1LC0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7415_14 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LA_1LC0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
