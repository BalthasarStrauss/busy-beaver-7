(* SBC7_5563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5563_00 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LE_1RE0RG_1LF1RB_1RA1LC_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5563_01 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LE_1RE1LG_1LF1RB_1RA1LC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5563_02 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_0LE1RB_---0LF_0LG1LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5563_03 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD1LC_0LE0LF_1RG1LC_0RA1LE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5563_04 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD1RF_0RE1LB_1LF1RC_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5563_05 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD1RF_0RE1LB_1LF1RG_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5563_06 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LC1LD_1RE0LF_1RA0RE_1LC0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5563_07 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LC1LD_1RE0LF_1RA0RE_1LC0LG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5563_08 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LC1LD_1RE0LF_1RA0RE_1LC0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_5563_09 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LD1RA_1LE---_0LG0LF_1LA0RF_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5563_10 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RF_0LE---_1LG0LF_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5563_11 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RF_0LE---_1LG0LF_1LA0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5563_12 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RF_0LE---_1LG1LB_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5563_13 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RF_0LE---_1LG1LF_1LA0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5563_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RF_0LE---_1LG1LF_1LA0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
