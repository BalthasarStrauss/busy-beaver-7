(* SBC7_876.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 876) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_876_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LG0RE_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_876_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0RE1RG_0LB0RA_1LG0LB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_876_02 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LB1LB_1RF0RE_0RA0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_876_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LB1LB_1RF0RE_1RA0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_876_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0RF_1LA1LE_1RD1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_876_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0RF_1LA1LE_1RD1RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_876_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0RG_0LD0RA_1LD0LG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_876_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0RG_1LA1LE_1RG1RD_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_876_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC1RG_0LD0RA_1LG0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_876_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC1RG_1LG0RA_1LG0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_876_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE1LA_0RB0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_1RE1RA_0LB0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_876_11 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE1LA_1RB0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_1RE1RA_1LB0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_876_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE1LA_1RB0LG_0LF0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_1RE1RA_1LB0RG_0RF0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_876_13 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE1LC_1RB0RG_0RE0RA_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_876_14 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE1LC_1RB1RG_0RE0RA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
