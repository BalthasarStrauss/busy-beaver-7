(* SBC7_434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_434_00 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_0RE1LB_1LD1RF_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_434_01 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_0RE1LB_1RF---_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_434_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_0RE1LD_1RF0LG_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_434_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_0RE1LD_1RF1LB_0RG1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_434_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LG_0RE1LC_1RF0LD_1LD1RD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RG_0LE1RC_1LF0RD_1RD1LD_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=010101 d1a=- *)
Lemma sbc7_434_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LA_1LA1RE_1RF0LG_0LE0RB_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_434_06 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1LE_1LA0LG_1LF0RD_0LC1RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD1RE_1RA0RG_1RF0LD_0RC1LD_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_434_07 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF0LB_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_434_08 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF0LB_0LG1RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_434_09 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF0LC_0LG1RE_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_434_10 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF0RD_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_434_11 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF0RD_0LG1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_434_12 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LG1LB_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_434_13 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LG1RB_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_434_14 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1RB_0LE0RA_1LF1RC_0LG1RG_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
