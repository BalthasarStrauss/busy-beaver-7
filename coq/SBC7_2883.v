(* SBC7_2883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2883_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_0LG0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2883_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_1RF0LF_1LA1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2883_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LE1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2883_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LF---_---1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2883_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LF---_0RG1LF_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2883_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LF---_0RG1LF_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2883_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LF---_1LA1LG_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2883_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LF---_1LG0RE_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2883_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_0LF0LG_0RE1LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_2883_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1RE_1RF---_1LA1LG_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2883_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_1RC0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2883_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_1RC0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2883_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_1RE0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2883_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_1RC0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2883_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_1RC0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.
