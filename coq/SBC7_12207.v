(* SBC7_12207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12207_00 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB1RD_0RF---_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12207_01 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB1RG_0RF---_0RA0RE_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12207_02 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB1RG_0RF---_0RA0RE_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12207_03 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_0LB1RG_0RF---_0RA0RE_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12207_04 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB0LD_1RF0RE_1RD0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12207_05 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12207_06 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12207_07 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12207_08 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12207_09 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB1RB_1RF0RE_0RD0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12207_10 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RF1LD_1RD0LE_0LB1LC_1RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12207_11 : ~halts (TM_from_str "1RB1RG_0LC0LD_---1LA_1LC1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12207_12 : ~halts (TM_from_str "1RB1RG_0LC0LD_---1LA_1LC1LE_1LF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12207_13 : ~halts (TM_from_str "1RB1RG_0LC0LD_---1LA_1LC1LE_1RF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12207_14 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LF1LD_0RE0LB_1RA0RD_1RG---_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.
