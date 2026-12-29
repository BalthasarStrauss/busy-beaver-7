(* SBC7_464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_464_00 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1LB0LG_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_464_01 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_464_02 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_464_03 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_464_04 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_464_05 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RA_0LF1LF_1RC0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_464_06 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE0RF_0LF1RB_1LD0LG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_464_07 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RB_1RE1RA_0LF1RB_1RC0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_464_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0LA_1RF0LC_1RA0RF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_464_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0LA_1RF0LC_1RA0RF_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_464_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0LC_1RF0LC_0RA0RF_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_464_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0LG_1RF0LC_1RA0RF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_464_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE0RC_1RF0LC_1RA0RF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_464_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0LD_1LE1LE_1RF0LC_1RA0RF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_464_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LB0RD_1LE0LG_1RF1LC_1LA0RF_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;0] 15000%N. Qed.
