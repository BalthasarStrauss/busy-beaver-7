(* SBC7_11005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11005_00 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RF_1LE0LB_1RB1LD_1RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11005_01 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RF_1LE0LG_1RB1LD_1RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11005_02 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RG_1LE0LB_1RF1LD_---0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11005_03 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RG_1LE1RD_1RC0LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11005_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RG_1LE1RD_1RC0LF_1RF0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11005_05 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RG_1LE1RD_1RC0LF_1RF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11005_06 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LE_0LE---_1LF0RA_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11005_07 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LE_1LB---_1LF0RA_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11005_08 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RF_1LA1LF_0RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11005_09 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RF_1LA1LF_1LG1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11005_10 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RF_1LA1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11005_11 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RF_1LA1RC_1LG1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11005_12 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RG_1LA1LG_---1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11005_13 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RG_1LA1LG_---1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11005_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LF_1LE0RG_1LA1LG_---1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
