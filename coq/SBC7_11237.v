(* SBC7_11237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_11237_00 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LE0LD_1RE0RB_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_01 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LG1RD_0RE0RF_0LF0RA_1LC---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_02 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_03 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_04 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_05 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_06 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_07 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11237_08 : ~halts (TM_from_str "1RB1RD_0LC1RD_0RD0LB_1RE---_1LF0RG_0RC0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_11237_09 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LE1LD_0RE0LF_1RF1RC_0LC0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11237_10 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RC1RD_0RE---_1LF0RA_0LG0RE_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11237_11 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RF1LD_0LE0RE_1LB1RG_0LF0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_11237_12 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RF1LD_0RE1LG_1RG0LB_1RA---_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11237_13 : ~halts (TM_from_str "1RB1RD_0LC1RE_0LD1LC_1RA1RB_0RA0RF_1RG0RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_11237_14 : ~halts (TM_from_str "1RB1RD_0LC1RE_0LE0LD_1RE0LE_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.
