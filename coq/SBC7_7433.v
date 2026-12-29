(* SBC7_7433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_00 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LA_1LC1RA_0RG0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_01 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LB_1LC1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_02 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LD_1LC1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_03 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LD_1LC1RA_0RG0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_04 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LG_1LC1RA_0RD0RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_05 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LG_1LC1RA_0RD0RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7433_06 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0LG_1LC1RA_0RD0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_07 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0RB_1LC1RA_---0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7433_08 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0RB_1LC1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7433_09 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0RB_1LC1RA_0RG0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_10 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0RF_1LC1RA_0LC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_11 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE0RG_1LC1RA_0RD0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7433_12 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LA1RD_0RE1LF_1LC1RA_---0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7433_13 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LG1RD_0RE---_1LF0RF_0LA0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_0RG1LD_0LE---_1RF0LF_0RA0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7433_14 : ~halts (TM_from_str "1RB1LC_0LC0LF_0RD1RD_0RE1LG_1LF1RD_0LA---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_0LD1LD_0LE1RG_1RF1LD_0RA---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
