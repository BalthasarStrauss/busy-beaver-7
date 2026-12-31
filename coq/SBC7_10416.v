(* SBC7_10416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10416_00 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RE_1LC0RB_0RC0RF_1RG0RC_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10416_01 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD---_1RE0LG_1LF0RB_0LA0RA_0LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10416_02 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD---_1RE0LG_1LF0RB_0LA0RA_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10416_03 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD0RB_1LE1RA_1LF0LA_---1RD_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10416_04 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD---_0RE1RF_1LF1RE_1RB0RD_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10416_05 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD1LC_1LC1RE_0RC1RF_0LB0RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_10416_06 : ~halts (TM_from_str "1RB1LG_1RC0LB_0LD0LC_0LA0RE_0RF1RB_1LC0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RB_0RD0RC_0RA0LE_0LF1LB_1RC0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10416_07 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LE_1RF0RB_0LA0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10416_08 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LE_1RF0RB_0LA0LA_0LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10416_09 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LE_1RF0RB_0LA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_10416_10 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LE_1RF0RB_0LA0RG_0LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10416_11 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LE_1RF0RB_1RG0LA_0LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10416_12 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD---_0RE0LG_1RF0RB_0LA0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10416_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_0LD0LE_0LA0RE_0RF0RF_1LC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_0RD0RE_0RA0LE_0LF0LF_1RC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10416_14 : ~halts (TM_from_str "1RB1LG_1RC0LC_0LD1LD_0LA0RE_0RF1LC_1LB1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_0RD1RD_0RA0LE_0LF1RC_1RB1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.
