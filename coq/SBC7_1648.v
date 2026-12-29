(* SBC7_1648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1648_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LC_0LE1LC_---1LF_0LG0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LD0RC_0RE1RC_---1RF_0RG0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1648_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LC_1RE1LA_0RD0RF_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1648_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LC_1RE1LA_0RD0RF_1LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1648_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LC_1RE1LA_0RD1RF_1LC---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1648_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD1LB_0RA0RE_1LB1RF_---1RA_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1648_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD1LB_0RA0RE_1LB1RF_---1RA_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1648_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1648_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0RD_1RG0LB_0LF0LF_1RC1LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1648_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA0LD_1LD0RF_0LD---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1648_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA0LD_1LD0RF_0LD---_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1648_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RF_1RD1LE_0LB0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1648_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RF_1RD1LE_1LB0RD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1648_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_0RE0RB_0LB---_0LB0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1648_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_0RE0RB_0LB---_0LD0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1648_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0LD_1LE---_0RA1LG_0LG1RF_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
