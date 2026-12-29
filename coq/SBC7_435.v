(* SBC7_435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_435_00 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF1RF_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_435_01 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LA0RA_1LF1RC_0LG1LB_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_435_02 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LA0RA_1LF1RF_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_435_03 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LA0RA_1LF1RF_0LG1RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_435_04 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LE0RA_1LF1RF_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_435_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_1LE0RA_1LF1RF_0LG1RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_435_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LB0LD_1LE0LB_1RG0LF_1LC0RA_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_435_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LB0LD_1LE0LD_1RG0LF_1LC0RA_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_435_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LB0LD_1LE1LB_1RG0LF_1LC0RA_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_435_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LC1RD_0RG1LE_0LD1RF_1RA0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_435_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LB_1RB0LF_1LF1RB_1LG1LC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RB_1LB0RF_1RF1LB_1RG1RC_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_435_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LG_1LB0LC_0RF1RE_1LF1LD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RG_1RB0RC_0LF1LE_1RF1RD_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_435_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RB0LF_1RC0LE_1LG1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1LB0RF_1LC0RE_1RG1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_435_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RB1LE_0LF1RF_0RG0LC_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1LB1RE_0RF1LF_0LG0RC_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_435_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RE0LF_1LB1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
