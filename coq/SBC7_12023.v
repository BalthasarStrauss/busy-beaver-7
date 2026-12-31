(* SBC7_12023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12023_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RD1LD_1LE0LB_1RA1LE_---1RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12023_01 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RD1LD_1RE0LB_1RA1LE_---1RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12023_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RE0LD_1LA---_1LD1RB_0LC1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LE0RD_1RA---_1RD1LB_0RC1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12023_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_0LD0RC_1RE1LG_0LA---_0RB0LC_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_0RD0LC_1LE1RG_0RA---_0LB0RC_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12023_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_0LD0RC_1RE1LG_1LA0LC_---0RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_0RD0LC_1LE1RG_1RA0RC_---0LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12023_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_0LE0LD_0RA0RG_0LF1LC_1RG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12023_06 : ~halts (TM_from_str "1RB1RF_1LC0RC_0LE0LD_0RA0RG_0LF1RE_1RG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12023_07 : ~halts (TM_from_str "1RB1RF_1LC0RC_0LE0LD_0RE---_1RF1LG_0RB0LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_0RE0RD_0LE---_1LF1RG_0LB0RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12023_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_0LE0LD_1LC0RF_1RF0LG_1RG---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12023_09 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG0RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG0LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12023_10 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG1RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG1LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12023_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0LD_1LE---_1RE0LF_0LG1RD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_0LA0RD_1RE---_1LE0RF_0RG1LD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12023_12 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0RD_0LE1LD_0LB1LG_1RB---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12023_13 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD0RB_1RE1RG_1LA0RF_0LE1LF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12023_14 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_1RA1LG_1LF1RD_0RE---_0LB1RC") c0.
Proof. solve_sbc7b_vm 25000%N 5%nat B E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 20000%N. Qed.
