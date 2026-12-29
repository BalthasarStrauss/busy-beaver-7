(* SBC7_4161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4161_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RG_1RB1LE_0LC0LF_1LD---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=011100 d1a=01 *)
Lemma sbc7_4161_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD---_1RE0LE_0RF1LB_0LG0LG_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [0;1;1;1;0;0] [0;0;1;0;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100100 d1=100111 d1a=1 *)
Lemma sbc7_4161_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0LD_1LE0RG_---1LA_1LC1LF_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;0] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4161_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0LF_1LE0RG_---1LA_0LC0LG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0LE0RG_0LE1LA_1LE0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0LE_0LE1LA_1LE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0LE_0LE1LA_1LE0LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0LE_0LE1LA_1LE0LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0LE_0LE1LA_1LE1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0LG_0RF---_1LG1LC_0LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0RD_0LE1LA_1LE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0RD_0LE1LA_1LE0LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0RD_0LE1LA_1LE0LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0RE_0LE1LA_1LE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_4161_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE0RE_0LE1LA_1LE0LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
