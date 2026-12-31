(* SBC7_10134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10134_00 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_0LE1RA_0RF0LB_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LE1RD_0RE1LA_0LF0RB_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10134_01 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_0LE1RA_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LE1RD_0RE1LA_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10134_02 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1RD_0RE0LF_1LF0RF_0LA1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LE1LD_0LE0RF_1RF0LF_0RA1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_10134_03 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1RD_1RC0RF_1LC0RA_1LE0LF_0LG1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10134_04 : ~halts (TM_from_str "1RB1LG_0LC---_1RF1LD_1RE0LA_1RA0RF_1RG0RB_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10134_05 : ~halts (TM_from_str "1RB1LG_0LC---_1RF1LD_1RE0LA_1RA0RF_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10134_06 : ~halts (TM_from_str "1RB1LG_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10134_07 : ~halts (TM_from_str "1RB1LG_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10134_08 : ~halts (TM_from_str "1RB1LG_0LC0LA_0RE0LD_1RC1LB_1RF0RC_1LB1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10134_09 : ~halts (TM_from_str "1RB1LG_0LC0LA_0RE0LD_1RC1LB_1RF0RC_1LF1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10134_10 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LC1LD_1LE1LB_1RF0RF_0RC1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RA_1RC1RD_1RE1RB_1LF0LF_0LC1LF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10134_11 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD0RD_0LE1RB_1RF1LC_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RA_1RD0LD_0RE1LB_1LF1RC_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10134_12 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10134_13 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_0LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10134_14 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RD1LC_0RE1RE_1RA1RF_0LA0RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
