(* SBC7_12456.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12456) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RD1RF_0RA0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RD1RF_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RD1RF_0RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RE1RF_0RA0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RE1RF_0RA0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RE1RF_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12456_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LC_1RE1RF_0RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12456_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LD_1RE1LC_0RF0LE_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12456_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LE_1RE1LC_0RF1LA_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12456_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LE_1RF1LB_---1LD_1LE0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12456_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LF_1RE1LC_0RF---_0RA0RE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12456_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LF_1RE1LC_0RF---_0RA0RE_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12456_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LG_1RE1LC_0RF0LE_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12456_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1RE_1LF1LB_1RA1LA_0RD0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12456_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LC0LD_---1LE_1LF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
