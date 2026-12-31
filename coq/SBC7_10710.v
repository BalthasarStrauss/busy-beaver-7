(* SBC7_10710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10710_00 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RB_1LB0RF_1LG1LD_0RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_10710_01 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RD_1LB0RG_1LB0LF_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_10710_02 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RE_0LC0RG_1LB0LF_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=101111 d1a=10111 *)
Lemma sbc7_10710_03 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RE_1LB0RG_1LB0LF_1RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [0;0;1;0;0;1] [1;0;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_10710_04 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB0RG_0RF1LF_0LD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_10710_05 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB0RG_1LB1LF_0LD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_10710_06 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB0RG_1LB1LF_0LD1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10710_07 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LE0RG_0RA1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10710_08 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LE0RG_0RF1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10710_09 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RB_0LE0RA_0RF---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10710_10 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10710_11 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10710_12 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10710_13 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10710_14 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RG_1LE0RA_0LB---_0LC0LD_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
