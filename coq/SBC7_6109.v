(* SBC7_6109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6109_00 : ~halts (TM_from_str "1RB0RF_0LC0LC_1LA1LD_1RE1LA_1RA1RD_0RG0LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6109_01 : ~halts (TM_from_str "1RB0RF_0LC0LC_1LG1LD_1RE1LA_1RA1RD_0RD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6109_02 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RC1LD_1LB1RE_1RA0RD_---0RG_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6109_03 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RC1LD_1LB1RE_1RA0RD_---1RG_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6109_04 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RC1LD_1LB1RE_1RA0RD_---1RG_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6109_05 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RC1LD_1LB1RE_1RA0RD_---1RG_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6109_06 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA1RE_0RB0LB_1RD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6109_07 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RD1LC_1RA1RE_1RD0LB_1RD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6109_08 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF0LD_1RE1LB_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6109_09 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF0LD_1RE1RB_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6109_10 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF1LD_0LE1LC_1RA0LG_1RE1RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6109_11 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF1LD_0LE1LC_1RA1RA_1RE0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6109_12 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF1LD_0LE1LC_1RA1RA_1RE1RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6109_13 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RG0RD_0LE---_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6109_14 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LD_0LE1LD_1RE1RA_0RG0RE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
