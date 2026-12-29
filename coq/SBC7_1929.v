(* SBC7_1929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1929_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LF_1RE---_1LA1RA_0LG1RE_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1929_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LF_1RE---_1LA1RA_0LG1RE_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1929_02 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0RA_1LE1LB_1RB0LF_0LA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1929_03 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0RE_1LE1LB_1RB0LF_0LA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1929_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1LG_0RE---_1LA0RD_1LB1RC_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1929_05 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1LG_0RE---_1LA0RD_1LB1RC_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1929_06 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1LG_0RE---_1LA0RD_1LG1RC_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1929_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD1LG_0RE---_1LA0RD_1LG1RC_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1929_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LC1RD_1LE0RF_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1929_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0LG_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1929_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0LG_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1929_11 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RF_1LE0RB_0RF1LF_0RA1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1929_12 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RF_1LE0RB_1RC1LF_0RA---_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1929_13 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RF_1LE0RB_1RG1LF_0RA---_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1929_14 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1LD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
