(* SBC7_10648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10648_00 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RG_1RE1RG_1LA---_1LC1LB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10648_01 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD0RG_1RE1RG_1LA---_1LC1LB_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10648_02 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RE_1LC1RG_1RA1LB_0LE1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10648_03 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RE_1LE1RG_1RA1LB_0LE1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10648_04 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RG_0RE1RG_1LA---_0LG1LC_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10648_05 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RG_1RE1RG_0LF---_0LG1LC_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10648_06 : ~halts (TM_from_str "1RB1RB_0RC0LF_1RD1RG_1RE1RG_1LA---_0LG1LC_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10648_07 : ~halts (TM_from_str "1RB1RB_0RC0LG_0RD0RB_1LE0RA_1LF---_0LG0RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10648_08 : ~halts (TM_from_str "1RB1RB_0RC0LG_0RD0RB_1LE0RA_1LF---_1RF1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10648_09 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LC1LD_0RD1LE_0LF---_1RA0LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RC1RD_0LD1RE_0RF---_1LA0RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10648_10 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1LF_1RB1LC_0RA---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1RF_1LB1RC_0LA---_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10648_11 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1RB_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10648_12 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD0RD_0LE1RF_1RF1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD0LD_0RE1LF_1LF1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10648_13 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1LF_0LE0LD_1RF1LC_0RA---_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD1RF_0RE0RD_1LF1RC_0LA---_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10648_14 : ~halts (TM_from_str "1RB1RB_0RC0LG_1LD1LF_0LE0RB_1RB1LC_0RA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1RD1RF_0RE0LB_1LB1RC_0LA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
