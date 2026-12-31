(* SBC7_12572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12572_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_---0LE_1RF1LE_1RA1LD_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12572_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_---0LE_1RF1LE_1RA1LD_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12572_02 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_---0LE_1RF1LE_1RA1LD_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12572_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0LC0LF_0RE1LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12572_04 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0LC0LF_0RE1LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12572_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0LC0LF_0RE1LF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12572_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0LC0LF_0RE1LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12572_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0RA0LF_1LB1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12572_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0RE0LF_1LB1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12572_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0RE0LF_1LB1LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12572_10 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0RE0LF_1LB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_12572_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RG0RE_1LC0LF_1LE0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12572_12 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_1RF0LE_1LD1LE_---1RA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_12572_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA0RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_12572_14 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA0RF_1LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
