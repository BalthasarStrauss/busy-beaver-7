(* SBC7_5611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5611_00 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB1RA_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5611_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB1RA_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5611_02 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_---0RE_1RA1RF_1RB1RA_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5611_03 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_0LG0RE_1RA1RF_---0RA_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5611_04 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE0LD_0RE1RA_0LB0RF_1RA1RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5611_05 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE0LD_0RE1RF_1RA1RE_0LC---_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5611_06 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE0LD_1LB0RC_1LC1RF_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE0RD_1RB0LC_1RC1LF_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5611_07 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1RA_1RC0RF_1RF---_0LG1RA_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5611_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_0LE1RF_1RF1LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_0RE1LF_1LF1RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5611_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RC1LF_0LG0LB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LC1RF_0RG0RB_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5611_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RC1LF_0LG0LB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LC1RF_0RG0RB_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5611_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RF1LG_0RE0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LF1RG_0LE0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5611_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RF1LG_1RE0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LF1RG_1LE0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5611_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RF1LG_1RF0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LF1RG_1LF0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5611_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1RA_0LE0RE_1LF0RC_1RC1LG_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
