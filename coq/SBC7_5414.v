(* SBC7_5414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RG_0LB1RF_0LG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1RF_1LE1RG_0LB1RG_0LG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LF_1LE0LG_0RA0LB_0LB---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LF_1LE1LF_0RA0LB_0LB0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LF_1LE1LF_0RA0RD_0LB0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_5414_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LF_1LE1RG_---0LB_1LG1RC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_06 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LG_0LE1LE_0RA0RF_1LG1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_07 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD1LF_1LE0LF_---0LB_1RG0RA_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_08 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD1LF_1LE0LF_1RE0LB_0RG0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5414_09 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LB1RA_1RE1LC_0RF---_0RG0RE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5414_10 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD0RG_1RE0LE_1LF0RA_1LB1LF_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5414_11 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD0RG_1RE0LE_1LF0RA_1LB1LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5414_12 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD1LF_0RE0LB_1LB1RG_0RA1LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5414_13 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RA_0LG1LE_1LF---_0RC0LD_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5414_14 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RA_0LG1LE_1LF---_1LD0LD_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.
