(* SBC7_1972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1972_00 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LE_1RE0RG_1LD0RF_1RD1RA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1972_01 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LF_0LE1LD_1RE1RF_0RA0RG_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LG_1RE1LD_0RF1RF_1RA0RE_0LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_03 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RA_1LE1LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_04 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RA_1RE1LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1972_05 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_0RE1LG_1RE1RF_0RA0RC_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1972_06 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_0RE1RG_1RE1RF_0RA0RC_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_07 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1LE0LC_1RF1LE_0RA1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_08 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1LE1LF_1RF1LE_0RA1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_1972_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RA1LG_1RF1RA_0RA1RE_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RE0LC_1RF1LE_0RA1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1972_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RE1LE_0LC1RF_0RE1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1972_12 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RE1LF_1RF1LE_0RA1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_1972_13 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RF_1LE1LF_0RD1RF_1RG0RA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1972_14 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RF_1LE1LF_0RD1RF_1RG0RA_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
