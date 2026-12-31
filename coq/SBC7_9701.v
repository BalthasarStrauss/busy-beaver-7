(* SBC7_9701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9701_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RD1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_0RG0LF_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC---_1RG0LF_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC0LC_0RD1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC0LC_0RE1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC0LD_0RD1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC0LD_0RE1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9701_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC0RG_0RD1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC0RG_0RD1RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC1LF_0RD1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9701_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC1RG_0RD1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LC_1RC1RG_1RG1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LD_0LF---_0RG0LF_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LD_0LF---_0RG1RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9701_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0RD_0RB0LD_1RC---_0RD0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
